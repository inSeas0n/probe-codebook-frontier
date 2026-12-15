// Zero-header sm_89 CUDA SMEM int16 O(N)-delta exact-integer engine for P70 (MIMO QPSK codebooks).
// Mechanical Wall #1: ZERO #include directives; ZERO floating-point correlation accumulation.
// Compiles cleanly via Ollama NVRTC 13.0 (--gpu-architecture=sm_89) + nvcuda.dll.

static __device__ __constant__ signed char c_re[4] = {1, 0, -1, 0};
static __device__ __constant__ signed char c_im[4] = {0, 1, 0, -1};

__device__ __forceinline__ int pair_index(int K, int a, int b) {
    return a * K - (a * (a + 1)) / 2 + (b - a - 1);
}

__device__ __forceinline__ unsigned long long splitmix64_next(unsigned long long &state) {
    state += 0x9e3779b97f4a7c15ULL;
    unsigned long long z = state;
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

__device__ __forceinline__ long long sq_norm(int re, int im) {
    return (long long)re * (long long)re + (long long)im * (long long)im;
}

__device__ __forceinline__ long long event_penalty(long long sq, int target_m, int w_hinge2, int w_hinge1, int w_tie) {
    if (sq > (long long)target_m) {
        long long exc = sq - (long long)target_m;
        return (long long)w_hinge2 * exc * exc + (long long)w_hinge1 * exc + (long long)w_tie;
    } else if (sq == (long long)target_m) {
        return (long long)w_tie;
    }
    return 0LL;
}

// Compute full exact correlation tables R_re, R_im and aggregate auto sums S_re, S_im in SMEM.
__device__ void recompute_tables_smem(
    int K, int N,
    const unsigned char* __restrict__ seq,
    short* __restrict__ R_re,
    short* __restrict__ R_im,
    short* __restrict__ S_re,
    short* __restrict__ S_im
) {
    int tid = threadIdx.x;
    int bdim = blockDim.x;
    int n_auto = K * (N - 1);
    int n_pairs = (K * (K - 1)) / 2;
    int n_cross_lags = 2 * N - 1;
    int total_ev = n_auto + n_pairs * n_cross_lags;

    for (int idx = tid; idx < total_ev; idx += bdim) {
        int re = 0;
        int im = 0;
        if (idx < n_auto) {
            int a = idx / (N - 1);
            int s = (idx % (N - 1)) + 1;
            const unsigned char* row = seq + a * N;
            for (int t = 0; t < N - s; ++t) {
                int diff = ((int)row[t + s] - (int)row[t]) & 3;
                re += (int)c_re[diff];
                im += (int)c_im[diff];
            }
        } else {
            int rem = idx - n_auto;
            int p_idx = rem / n_cross_lags;
            int tau = (rem % n_cross_lags) - (N - 1);
            // Recover (a, b) with 0 <= a < b < K
            int a = 0;
            int rem_p = p_idx;
            while (rem_p >= (K - 1 - a)) {
                rem_p -= (K - 1 - a);
                a++;
            }
            int b = a + 1 + rem_p;
            const unsigned char* ra = seq + a * N;
            const unsigned char* rb = seq + b * N;
            int t_lo = (tau < 0) ? (-tau) : 0;
            int t_hi = (tau > 0) ? (N - tau) : N;
            for (int t = t_lo; t < t_hi; ++t) {
                int diff = ((int)ra[t + tau] - (int)rb[t]) & 3;
                re += (int)c_re[diff];
                im += (int)c_im[diff];
            }
        }
        R_re[idx] = (short)re;
        R_im[idx] = (short)im;
    }
    __syncthreads();

    for (int s_idx = tid; s_idx < N - 1; s_idx += bdim) {
        int sr = 0;
        int si = 0;
        for (int a = 0; a < K; ++a) {
            int eidx = a * (N - 1) + s_idx;
            sr += (int)R_re[eidx];
            si += (int)R_im[eidx];
        }
        S_re[s_idx] = (short)sr;
        S_im[s_idx] = (short)si;
    }
    __syncthreads();
}

// Compute exact (M, C, E) and target-ladder counters from SMEM R tables.
__device__ void reduce_exact_score_smem(
    int K, int N, int target_m,
    const short* __restrict__ R_re,
    const short* __restrict__ R_im,
    int* __restrict__ s_red_i,
    long long* __restrict__ s_red_ll,
    int &out_M, int &out_C, long long &out_E, int &out_n_above
) {
    int tid = threadIdx.x;
    int bdim = blockDim.x;
    int n_auto = K * (N - 1);
    int n_pairs = (K * (K - 1)) / 2;
    int total_ev = n_auto + n_pairs * (2 * N - 1);

    int local_M = -1;
    int local_C = 0;
    long long local_E = 0;
    int local_above = 0;

    for (int idx = tid; idx < total_ev; idx += bdim) {
        int re = (int)R_re[idx];
        int im = (int)R_im[idx];
        int sq = re * re + im * im;
        local_E += (long long)sq;
        if (sq > target_m) local_above++;
        if (sq > local_M) {
            local_M = sq;
            local_C = 1;
        } else if (sq == local_M) {
            local_C++;
        }
    }

    s_red_i[tid] = local_M;
    s_red_i[bdim + tid] = local_C;
    s_red_i[2 * bdim + tid] = local_above;
    s_red_ll[tid] = local_E;
    __syncthreads();

    for (int stride = bdim >> 1; stride > 0; stride >>= 1) {
        if (tid < stride) {
            int m1 = s_red_i[tid];
            int c1 = s_red_i[bdim + tid];
            int m2 = s_red_i[tid + stride];
            int c2 = s_red_i[bdim + tid + stride];
            if (m2 > m1) {
                s_red_i[tid] = m2;
                s_red_i[bdim + tid] = c2;
            } else if (m2 == m1) {
                s_red_i[bdim + tid] = c1 + c2;
            }
            s_red_i[2 * bdim + tid] += s_red_i[2 * bdim + tid + stride];
            s_red_ll[tid] += s_red_ll[tid + stride];
        }
        __syncthreads();
    }

    out_M = s_red_i[0];
    out_C = s_red_i[bdim];
    out_n_above = s_red_i[2 * bdim];
    out_E = s_red_ll[0];
}

// Exact O(K*N) single-symbol move delta evaluator (READ-ONLY on SMEM, ZERO float ops!).
__device__ void eval_single_move_delta(
    int K, int N, int target_m, int w_hinge2, int w_hinge1, int w_tie, int w_energy,
    int k, int t, int new_p,
    const unsigned char* __restrict__ seq,
    const short* __restrict__ R_re,
    const short* __restrict__ R_im,
    const short* __restrict__ S_re,
    const short* __restrict__ S_im,
    long long &out_d_pot,
    int &out_d_above,
    long long &out_d_E
) {
    int old_p = (int)seq[k * N + t];
    int dr = (int)c_re[new_p] - (int)c_re[old_p];
    int di = (int)c_im[new_p] - (int)c_im[old_p];
    int n_auto = K * (N - 1);
    int n_cross_lags = 2 * N - 1;

    long long d_pen = 0;
    long long d_E = 0;
    int d_above = 0;

    // 1. Autocorrelation lags s in [1, N-1] of channel k (and exact Parseval energy via S(s))
    const unsigned char* row_k = seq + k * N;
    int auto_base = k * (N - 1);
    for (int s = 1; s < N; ++s) {
        int dR_re = 0;
        int dR_im = 0;
        if (t >= s) {
            int p_lo = (int)row_k[t - s];
            int xr = (int)c_re[p_lo];
            int xi = (int)c_im[p_lo];
            dR_re += dr * xr + di * xi;
            dR_im += di * xr - dr * xi;
        }
        if (t + s < N) {
            int p_hi = (int)row_k[t + s];
            int xr = (int)c_re[p_hi];
            int xi = (int)c_im[p_hi];
            dR_re += xr * dr + xi * di;
            dR_im += xi * dr - xr * di;
        }
        if (dR_re != 0 || dR_im != 0) {
            int eidx = auto_base + (s - 1);
            int ore = (int)R_re[eidx];
            int oim = (int)R_im[eidx];
            int nre = ore + dR_re;
            int nim = oim + dR_im;
            long long osq = sq_norm(ore, oim);
            long long nsq = sq_norm(nre, nim);
            d_pen += event_penalty(nsq, target_m, w_hinge2, w_hinge1, w_tie)
                   - event_penalty(osq, target_m, w_hinge2, w_hinge1, w_tie);
            if (nsq > (long long)target_m) d_above++;
            if (osq > (long long)target_m) d_above--;

            // Exact Parseval energy delta via aggregate autocorrelation sum S(s)
            int sre = (int)S_re[s - 1];
            int sim = (int)S_im[s - 1];
            d_E += sq_norm(sre + dR_re, sim + dR_im) - sq_norm(sre, sim);
        }
    }

    // 2. Cross-correlation lags with all other channels b != k (exactly N lags per channel!)
    for (int b = 0; b < K; ++b) {
        if (b == k) continue;
        const unsigned char* row_b = seq + b * N;
        if (k < b) {
            int p_idx = pair_index(K, k, b);
            int c_base = n_auto + p_idx * n_cross_lags + (N - 1);
            for (int u = 0; u < N; ++u) {
                int pb = (int)row_b[u];
                int br = (int)c_re[pb];
                int bi = (int)c_im[pb];
                int dR_re = dr * br + di * bi;
                int dR_im = di * br - dr * bi;
                int tau = t - u;
                int eidx = c_base + tau;
                int ore = (int)R_re[eidx];
                int oim = (int)R_im[eidx];
                long long osq = sq_norm(ore, oim);
                long long nsq = sq_norm(ore + dR_re, oim + dR_im);
                d_pen += event_penalty(nsq, target_m, w_hinge2, w_hinge1, w_tie)
                       - event_penalty(osq, target_m, w_hinge2, w_hinge1, w_tie);
                if (nsq > (long long)target_m) d_above++;
                if (osq > (long long)target_m) d_above--;
            }
        } else {
            int p_idx = pair_index(K, b, k);
            int c_base = n_auto + p_idx * n_cross_lags + (N - 1);
            for (int v = 0; v < N; ++v) {
                int pb = (int)row_b[v];
                int br = (int)c_re[pb];
                int bi = (int)c_im[pb];
                int dR_re = br * dr + bi * di;
                int dR_im = bi * dr - br * di;
                int tau = v - t;
                int eidx = c_base + tau;
                int ore = (int)R_re[eidx];
                int oim = (int)R_im[eidx];
                long long osq = sq_norm(ore, oim);
                long long nsq = sq_norm(ore + dR_re, oim + dR_im);
                d_pen += event_penalty(nsq, target_m, w_hinge2, w_hinge1, w_tie)
                       - event_penalty(osq, target_m, w_hinge2, w_hinge1, w_tie);
                if (nsq > (long long)target_m) d_above++;
                if (osq > (long long)target_m) d_above--;
            }
        }
    }

    out_d_pot = d_pen + (long long)w_energy * d_E;
    out_d_above = d_above;
    out_d_E = d_E;
}

// Apply exact O(K*N) single-symbol move in parallel across block threads into SMEM tables.
__device__ void apply_single_move_smem(
    int K, int N,
    int k, int t, int new_p,
    unsigned char* __restrict__ seq,
    short* __restrict__ R_re,
    short* __restrict__ R_im,
    short* __restrict__ S_re,
    short* __restrict__ S_im
) {
    int tid = threadIdx.x;
    int bdim = blockDim.x;
    int old_p = (int)seq[k * N + t];
    if (old_p == new_p) return;

    int dr = (int)c_re[new_p] - (int)c_re[old_p];
    int di = (int)c_im[new_p] - (int)c_im[old_p];
    int n_auto = K * (N - 1);
    int n_cross_lags = 2 * N - 1;

    const unsigned char* row_k = seq + k * N;
    int auto_base = k * (N - 1);

    // 1. Update auto lags of channel k and aggregate S(s)
    for (int s = 1 + tid; s < N; s += bdim) {
        int dR_re = 0;
        int dR_im = 0;
        if (t >= s) {
            int p_lo = (int)row_k[t - s];
            int xr = (int)c_re[p_lo];
            int xi = (int)c_im[p_lo];
            dR_re += dr * xr + di * xi;
            dR_im += di * xr - dr * xi;
        }
        if (t + s < N) {
            int p_hi = (int)row_k[t + s];
            int xr = (int)c_re[p_hi];
            int xi = (int)c_im[p_hi];
            dR_re += xr * dr + xi * di;
            dR_im += xi * dr - xr * di;
        }
        int eidx = auto_base + (s - 1);
        R_re[eidx] = (short)((int)R_re[eidx] + dR_re);
        R_im[eidx] = (short)((int)R_im[eidx] + dR_im);
        S_re[s - 1] = (short)((int)S_re[s - 1] + dR_re);
        S_im[s - 1] = (short)((int)S_im[s - 1] + dR_im);
    }

    // 2. Update cross lags across all (K - 1) * N entries in parallel
    int total_cross_updates = (K - 1) * N;
    for (int idx = tid; idx < total_cross_updates; idx += bdim) {
        int bi_ord = idx / N;
        int u = idx % N;
        int b = (bi_ord < k) ? bi_ord : (bi_ord + 1);
        int pb = (int)seq[b * N + u];
        int br = (int)c_re[pb];
        int bi = (int)c_im[pb];
        if (k < b) {
            int p_idx = pair_index(K, k, b);
            int eidx = n_auto + p_idx * n_cross_lags + (N - 1) + (t - u);
            int dR_re = dr * br + di * bi;
            int dR_im = di * br - dr * bi;
            R_re[eidx] = (short)((int)R_re[eidx] + dR_re);
            R_im[eidx] = (short)((int)R_im[eidx] + dR_im);
        } else {
            int p_idx = pair_index(K, b, k);
            int eidx = n_auto + p_idx * n_cross_lags + (N - 1) + (u - t);
            int dR_re = br * dr + bi * di;
            int dR_im = bi * dr - br * di;
            R_re[eidx] = (short)((int)R_re[eidx] + dR_re);
            R_im[eidx] = (short)((int)R_im[eidx] + dR_im);
        }
    }
    __syncthreads();
    if (tid == 0) {
        seq[k * N + t] = (unsigned char)new_p;
    }
    __syncthreads();
}

// Kernel 1: Exactness differential oracle — applies `n_moves` deterministic (k, t, new_p) moves
// using incremental O(N)-delta SMEM updates and records (M, C, E) + delta_E after EVERY move.
extern "C" __global__ void p70_verify_delta_kernel(
    int K, int N, int n_moves,
    unsigned char* __restrict__ io_seq,
    const int* __restrict__ moves_k,
    const int* __restrict__ moves_t,
    const int* __restrict__ moves_p,
    int* __restrict__ out_M,
    int* __restrict__ out_C,
    long long* __restrict__ out_E,
    long long* __restrict__ out_delta_E
) {
    extern __shared__ unsigned char smem[];
    int tid = threadIdx.x;
    int bdim = blockDim.x;
    int n_auto = K * (N - 1);
    int n_pairs = (K * (K - 1)) / 2;
    int total_ev = n_auto + n_pairs * (2 * N - 1);

    // Align SMEM pointers cleanly (8-byte alignment for long long first)
    long long* s_red_ll = (long long*)smem;                                         // bdim * 8 B
    int* s_red_i = (int*)(s_red_ll + bdim);                                         // 3 * bdim * 4 B
    short* R_re = (short*)(s_red_i + 3 * bdim);                                     // total_ev * 2 B
    short* R_im = R_re + total_ev;                                                  // total_ev * 2 B
    short* S_re = R_im + total_ev;                                                  // (N - 1) * 2 B
    short* S_im = S_re + (N - 1);                                                   // (N - 1) * 2 B
    unsigned char* seq = (unsigned char*)(S_im + (N - 1));                          // K * N B

    for (int i = tid; i < K * N; i += bdim) {
        seq[i] = io_seq[i];
    }
    __syncthreads();

    recompute_tables_smem(K, N, seq, R_re, R_im, S_re, S_im);

    for (int step = 0; step < n_moves; ++step) {
        int k = moves_k[step];
        int t = moves_t[step];
        int np = moves_p[step];

        long long d_pot = 0;
        int d_above = 0;
        long long d_E = 0;
        if (tid == 0) {
            eval_single_move_delta(K, N, 10, 1, 1, 1, 1, k, t, np, seq, R_re, R_im, S_re, S_im, d_pot, d_above, d_E);
            out_delta_E[step] = d_E;
        }
        __syncthreads();

        apply_single_move_smem(K, N, k, t, np, seq, R_re, R_im, S_re, S_im);

        int cur_M = 0, cur_C = 0, cur_ab = 0;
        long long cur_E = 0;
        reduce_exact_score_smem(K, N, 10, R_re, R_im, s_red_i, s_red_ll, cur_M, cur_C, cur_E, cur_ab);
        if (tid == 0) {
            out_M[step] = cur_M;
            out_C[step] = cur_C;
            out_E[step] = cur_E;
        }
        __syncthreads();
    }

    for (int i = tid; i < K * N; i += bdim) {
        io_seq[i] = seq[i];
    }
}

// Helper: check if integer m is a sum of two squares (exact, for S2S target ladder stepping).
__device__ __forceinline__ int is_s2s_dev(int m) {
    if (m < 0) return 0;
    if (m == 0) return 1;
    int x = m;
    while ((x & 1) == 0) x >>= 1;
    for (int p = 3; p * p <= x; p += 2) {
        if (x % p == 0) {
            int e = 0;
            while (x % p == 0) {
                x /= p;
                e++;
            }
            if ((p & 3) == 3 && (e & 1) == 1) return 0;
        }
    }
    if (x > 1 && (x & 3) == 3) return 0;
    return 1;
}

__device__ __forceinline__ int prev_s2s_dev(int m) {
    int v = m - 1;
    while (v > 1 && !is_s2s_dev(v)) v--;
    return (v < 1) ? 1 : v;
}

// Kernel 2: Multi-replica SMEM Tabu + Parallel Tempering + Active-Peak Kick + Ruin-and-Recreate.
// One thread block (128 threads) owns one replica completely in SMEM.
extern "C" __global__ void p70_tabu_pt_kernel(
    int K, int N,
    int n_steps,
    int init_target_m,
    int mode_polish_ce,        // 0 = walk S2S M-ladder down; 1 = hold target_m and polish C & E
    int tabu_tenure_base,
    int kick_stagnation,       // steps without improvement before active-peak 2-opt / ruin kick
    int w_hinge2, int w_hinge1, int w_tie, int w_energy,
    unsigned char* __restrict__ cur_seqs,      // [n_rep * K * N]
    unsigned char* __restrict__ best_seqs,     // [n_rep * K * N]
    int* __restrict__ best_M,                  // [n_rep]
    int* __restrict__ best_C,                  // [n_rep]
    long long* __restrict__ best_E,            // [n_rep]
    int* __restrict__ rep_target_m,            // [n_rep]
    const int* __restrict__ rep_noise_scale,   // [n_rep] integer temperature noise scale (>= 0)
    unsigned long long* __restrict__ rng_states // [n_rep]
) {
    extern __shared__ unsigned char smem[];
    int rep = blockIdx.x;
    int tid = threadIdx.x;
    int bdim = blockDim.x;
    int kn = K * N;
    int n_auto = K * (N - 1);
    int n_pairs = (K * (K - 1)) / 2;
    int total_ev = n_auto + n_pairs * (2 * N - 1);

    // SMEM layout (8-byte aligned first):
    long long* s_red_ll = (long long*)smem;                         // bdim * 8 B
    long long* s_mv_score = s_red_ll + bdim;                        // bdim * 8 B
    int* s_red_i = (int*)(s_mv_score + bdim);                       // 3 * bdim * 4 B
    int* s_mv_idx = s_red_i + 3 * bdim;                             // bdim * 4 B
    int* s_mv_dabove = s_mv_idx + bdim;                             // bdim * 4 B
    int* tabu_until = s_mv_dabove + bdim;                           // K * N * 4 B
    short* R_re = (short*)(tabu_until + kn);                        // total_ev * 2 B
    short* R_im = R_re + total_ev;                                  // total_ev * 2 B
    short* S_re = R_im + total_ev;                                  // (N - 1) * 2 B
    short* S_im = S_re + (N - 1);                                   // (N - 1) * 2 B
    unsigned char* seq = (unsigned char*)(S_im + (N - 1));          // K * N B

    // Load current sequence and initialize tabu array
    for (int i = tid; i < kn; i += bdim) {
        seq[i] = cur_seqs[rep * kn + i];
        tabu_until[i] = 0;
    }
    __syncthreads();

    recompute_tables_smem(K, N, seq, R_re, R_im, S_re, S_im);

    __shared__ int s_target_m;
    __shared__ int s_cur_M;
    __shared__ int s_cur_C;
    __shared__ int s_cur_above;
    __shared__ long long s_cur_E;
    __shared__ int s_best_M;
    __shared__ int s_best_C;
    __shared__ long long s_best_E;
    __shared__ long long s_cur_pot;
    __shared__ long long s_best_pot;
    __shared__ int s_stagnation;
    __shared__ int s_chosen_mv;
    __shared__ long long s_chosen_dpot;
    __shared__ int s_kick_k1, s_kick_t1, s_kick_p1;
    __shared__ int s_kick_k2, s_kick_t2, s_kick_p2;
    __shared__ unsigned long long s_rng;

    if (tid == 0) {
        int tm = rep_target_m[rep];
        s_target_m = (tm > 0) ? tm : init_target_m;
        s_best_M = best_M[rep];
        s_best_C = best_C[rep];
        s_best_E = best_E[rep];
        s_stagnation = 0;
        s_rng = rng_states[rep];
    }
    __syncthreads();

    int init_M = 0, init_C = 0, init_ab = 0;
    long long init_E = 0;
    reduce_exact_score_smem(K, N, s_target_m, R_re, R_im, s_red_i, s_red_ll, init_M, init_C, init_E, init_ab);
    if (tid == 0) {
        s_cur_M = init_M;
        s_cur_C = init_C;
        s_cur_E = init_E;
        s_cur_above = init_ab;
        if (s_best_M <= 0 || init_M < s_best_M ||
            (init_M == s_best_M && (init_C < s_best_C || (init_C == s_best_C && init_E < s_best_E)))) {
            s_best_M = init_M;
            s_best_C = init_C;
            s_best_E = init_E;
            for (int i = 0; i < kn; ++i) best_seqs[rep * kn + i] = seq[i];
        }
        if (!mode_polish_ce && init_M <= s_target_m) {
            s_target_m = prev_s2s_dev(init_M);
        }
    }
    __syncthreads();

    // Compute exact initial potential at active s_target_m (and refresh s_cur_above)
    {
        long long local_pot = 0;
        int local_ab2 = 0;
        int tm0 = s_target_m;
        for (int idx = tid; idx < total_ev; idx += bdim) {
            long long sq = sq_norm((int)R_re[idx], (int)R_im[idx]);
            local_pot += event_penalty(sq, tm0, w_hinge2, w_hinge1, w_tie);
            if (sq > (long long)tm0) local_ab2++;
        }
        s_red_ll[tid] = local_pot;
        s_red_i[tid] = local_ab2;
        __syncthreads();
        for (int stride = bdim >> 1; stride > 0; stride >>= 1) {
            if (tid < stride) {
                s_red_ll[tid] += s_red_ll[tid + stride];
                s_red_i[tid] += s_red_i[tid + stride];
            }
            __syncthreads();
        }
        if (tid == 0) {
            s_cur_pot = s_red_ll[0] + (long long)w_energy * s_cur_E;
            s_best_pot = s_cur_pot;
            s_cur_above = s_red_i[0];
        }
        __syncthreads();
    }

    int n_moves_total = K * N * 3;
    int noise_scale = rep_noise_scale[rep];
    // Per-thread deterministic avalanche RNG for tie-breaking & PT Boltzmann jitter
    unsigned long long thr_rng = s_rng ^ ((unsigned long long)(tid + 1) * 0x9e3779b97f4a7c15ULL);
    splitmix64_next(thr_rng);

    for (int step = 1; step <= n_steps; ++step) {
        int tm = s_target_m;
        int cur_ab = s_cur_above;
        long long cur_pot = s_cur_pot;
        long long best_pot = s_best_pot;
        long long my_best_sc = (1LL << 60);
        long long my_best_dpot = 0;
        int my_best_mv = -1;
        int my_best_dab = 0;

        // Evaluate ALL 3 * K * N single-symbol moves (t = 0..N-1; row-0 normalized on extract by T4c!)
        for (int mv = tid; mv < n_moves_total; mv += bdim) {
            int cell = mv / 3;
            int off = (mv % 3) + 1;
            int k = cell / N;
            int t = cell % N;
            int old_p = (int)seq[k * N + t];
            int new_p = (old_p + off) & 3;

            long long d_pot = 0;
            int d_ab = 0;
            long long d_E = 0;
            eval_single_move_delta(
                K, N, tm, w_hinge2, w_hinge1, w_tie, w_energy,
                k, t, new_p, seq, R_re, R_im, S_re, S_im,
                d_pot, d_ab, d_E
            );

            int is_tabu = (tabu_until[k * N + t] > step);
            // Proper aspiration: ONLY override tabu if we solve target_m from cur_ab > 0,
            // or achieve a strictly new best potential at the active target_m!
            int aspiration = (cur_ab > 0 && cur_ab + d_ab == 0) || (cur_pot + d_pot < best_pot);
            if (is_tabu && !aspiration) {
                continue;
            }

            // Exact integer temperature jitter + unbiased randomized tie-breaking (<< 8 + tie_bits)
            unsigned long long r = splitmix64_next(thr_rng);
            // Hot replicas (noise_scale >= 4*w_hinge1) stochastically subsample 50% of neighborhood
            // to prevent argmin extreme-value concentration and widen basin exploration.
            if (noise_scale >= 4 * w_hinge1 && ((r >> 48) & 1ULL) != 0ULL && !aspiration) {
                continue;
            }
            long long eff_pot = d_pot;
            if (noise_scale > 0) {
                long long jitter = (long long)(r % (unsigned long long)(noise_scale + 1));
                eff_pot += jitter;
            }
            long long eff_sc = (eff_pot << 8) | (long long)((r >> 32) & 0xFFULL);
            if (eff_sc < my_best_sc) {
                my_best_sc = eff_sc;
                my_best_dpot = d_pot;
                my_best_mv = mv;
                my_best_dab = d_ab;
            }
        }

        s_mv_score[tid] = my_best_sc;
        s_red_ll[tid] = my_best_dpot;
        s_mv_idx[tid] = my_best_mv;
        s_mv_dabove[tid] = my_best_dab;
        __syncthreads();

        // Block reduction for best move
        for (int stride = bdim >> 1; stride > 0; stride >>= 1) {
            if (tid < stride) {
                if (s_mv_score[tid + stride] < s_mv_score[tid]) {
                    s_mv_score[tid] = s_mv_score[tid + stride];
                    s_red_ll[tid] = s_red_ll[tid + stride];
                    s_mv_idx[tid] = s_mv_idx[tid + stride];
                    s_mv_dabove[tid] = s_mv_dabove[tid + stride];
                }
            }
            __syncthreads();
        }

        if (tid == 0) {
            s_chosen_mv = s_mv_idx[0];
            s_chosen_dpot = s_red_ll[0];
            if (s_chosen_mv >= 0) {
                s_cur_above += s_mv_dabove[0];
                s_cur_pot += s_chosen_dpot;
                if (s_cur_pot < s_best_pot) {
                    s_best_pot = s_cur_pot;
                }
            }
        }
        __syncthreads();

        int chosen = s_chosen_mv;
        if (chosen >= 0) {
            int cell = chosen / 3;
            int off = (chosen % 3) + 1;
            int k = cell / N;
            int t = cell % N;
            int new_p = ((int)seq[k * N + t] + off) & 3;

            apply_single_move_smem(K, N, k, t, new_p, seq, R_re, R_im, S_re, S_im);

            if (tid == 0) {
                unsigned long long r = splitmix64_next(s_rng);
                int tenure = tabu_tenure_base + (int)(r % (unsigned long long)(tabu_tenure_base / 2 + 4));
                tabu_until[k * N + t] = step + tenure;
            }
            __syncthreads();
        }

        // Exact (M, C, E) check EVERY step so zero global-best visits are ever missed!
        {
            int cM = 0, cC = 0, cAb = 0;
            long long cE = 0;
            reduce_exact_score_smem(K, N, s_target_m, R_re, R_im, s_red_i, s_red_ll, cM, cC, cE, cAb);
            int target_dropped = 0;
            if (tid == 0) {
                s_cur_M = cM;
                s_cur_C = cC;
                s_cur_E = cE;
                s_cur_above = cAb;
                int improved = (cM < s_best_M) ||
                               (cM == s_best_M && (cC < s_best_C || (cC == s_best_C && cE < s_best_E)));
                if (improved) {
                    s_best_M = cM;
                    s_best_C = cC;
                    s_best_E = cE;
                    s_stagnation = 0;
                    for (int i = 0; i < kn; ++i) best_seqs[rep * kn + i] = seq[i];
                } else {
                    s_stagnation++;
                }
                // Step down the exact S2S target ladder whenever M <= s_target_m!
                if (!mode_polish_ce && cM <= s_target_m) {
                    s_target_m = prev_s2s_dev(cM);
                    s_stagnation = 0;
                    target_dropped = 1;
                }
            }
            __syncthreads();

            // Refresh s_cur_pot, s_best_pot, s_cur_above whenever s_target_m steps down
            if (!mode_polish_ce && cM <= tm) {
                long long lp = 0;
                int lab = 0;
                int new_tm = s_target_m;
                for (int idx = tid; idx < total_ev; idx += bdim) {
                    long long sq = sq_norm((int)R_re[idx], (int)R_im[idx]);
                    lp += event_penalty(sq, new_tm, w_hinge2, w_hinge1, w_tie);
                    if (sq > (long long)new_tm) lab++;
                }
                s_red_ll[tid] = lp;
                s_red_i[tid] = lab;
                __syncthreads();
                for (int stride = bdim >> 1; stride > 0; stride >>= 1) {
                    if (tid < stride) {
                        s_red_ll[tid] += s_red_ll[tid + stride];
                        s_red_i[tid] += s_red_i[tid + stride];
                    }
                    __syncthreads();
                }
                if (tid == 0) {
                    s_cur_pot = s_red_ll[0] + (long long)w_energy * s_cur_E;
                    s_best_pot = s_cur_pot;
                    s_cur_above = s_red_i[0];
                }
                __syncthreads();
            }
            (void)target_dropped;
        }

        // Active-peak guided 2-opt / 3-opt kick when stagnated
        if (kick_stagnation > 0 && s_stagnation >= kick_stagnation) {
            if (tid == 0) {
                s_stagnation = 0;
                unsigned long long r1 = splitmix64_next(s_rng);
                int bad_k1 = (int)(r1 % (unsigned long long)K);
                int bad_k2 = (int)((r1 >> 8) % (unsigned long long)K);
                int start_ev = (int)((r1 >> 16) % (unsigned long long)total_ev);
                for (int probe = 0; probe < total_ev; ++probe) {
                    int eidx = (start_ev + probe) % total_ev;
                    int sq = (int)R_re[eidx] * (int)R_re[eidx] + (int)R_im[eidx] * (int)R_im[eidx];
                    if (sq >= s_cur_M) {
                        if (eidx < n_auto) {
                            bad_k1 = eidx / (N - 1);
                            bad_k2 = bad_k1;
                        } else {
                            int rem = eidx - n_auto;
                            int p_idx = rem / (2 * N - 1);
                            int a = 0;
                            while (p_idx >= (K - 1 - a)) { p_idx -= (K - 1 - a); a++; }
                            bad_k1 = a;
                            bad_k2 = a + 1 + p_idx;
                        }
                        break;
                    }
                }
                unsigned long long r2 = splitmix64_next(s_rng);
                s_kick_k1 = bad_k1;
                s_kick_t1 = (int)(r2 % (unsigned long long)N);
                s_kick_p1 = ((int)seq[s_kick_k1 * N + s_kick_t1] + 1 + (int)((r2 >> 16) % 3ULL)) & 3;
                unsigned long long r3 = splitmix64_next(s_rng);
                s_kick_k2 = bad_k2;
                s_kick_t2 = (int)(r3 % (unsigned long long)N);
                s_kick_p2 = ((int)seq[s_kick_k2 * N + s_kick_t2] + 1 + (int)((r3 >> 16) % 3ULL)) & 3;
                // Lock kicked symbols briefly so search explores new basin instead of immediately undoing
                tabu_until[s_kick_k1 * N + s_kick_t1] = step + tabu_tenure_base;
                tabu_until[s_kick_k2 * N + s_kick_t2] = step + tabu_tenure_base;
            }
            __syncthreads();
            apply_single_move_smem(K, N, s_kick_k1, s_kick_t1, s_kick_p1, seq, R_re, R_im, S_re, S_im);
            apply_single_move_smem(K, N, s_kick_k2, s_kick_t2, s_kick_p2, seq, R_re, R_im, S_re, S_im);
            int cM = 0, cC = 0, cAb = 0;
            long long cE = 0;
            reduce_exact_score_smem(K, N, s_target_m, R_re, R_im, s_red_i, s_red_ll, cM, cC, cE, cAb);
            long long lp = 0;
            int tm_k = s_target_m;
            for (int idx = tid; idx < total_ev; idx += bdim) {
                long long sq = sq_norm((int)R_re[idx], (int)R_im[idx]);
                lp += event_penalty(sq, tm_k, w_hinge2, w_hinge1, w_tie);
            }
            s_red_ll[tid] = lp;
            __syncthreads();
            for (int stride = bdim >> 1; stride > 0; stride >>= 1) {
                if (tid < stride) s_red_ll[tid] += s_red_ll[tid + stride];
                __syncthreads();
            }
            if (tid == 0) {
                s_cur_M = cM;
                s_cur_C = cC;
                s_cur_E = cE;
                s_cur_above = cAb;
                s_cur_pot = s_red_ll[0] + (long long)w_energy * cE;
                // Reset local best_pot after kick so new basin gets fresh aspiration threshold
                s_best_pot = s_cur_pot;
            }
            __syncthreads();
        }
    }

    // Write back replica state for host-side Parallel Tempering exchange & checkpointing
    for (int i = tid; i < kn; i += bdim) {
        cur_seqs[rep * kn + i] = seq[i];
    }
    if (tid == 0) {
        best_M[rep] = s_best_M;
        best_C[rep] = s_best_C;
        best_E[rep] = s_best_E;
        rep_target_m[rep] = s_target_m;
        rng_states[rep] = s_rng;
    }
}


// Lookup exact integer penalty from 512-entry SMEM table with monotone quadratic tail for sq >= 512.
__device__ __forceinline__ long long lut_penalty(long long sq, const long long* __restrict__ pen_lut) {
    if (sq < 512LL) return pen_lut[(int)sq];
    long long d = sq - 511LL;
    long long slope = pen_lut[511] - pen_lut[510];
    if (slope < 1024LL) slope = 1024LL;
    return pen_lut[511] + d * slope + d * d * 1024LL;
}

// Kernel 3: Ultra-fast 64-thread/replica Exact-Integer Parallel Tempering Metropolis-Hastings SA.
// Evaluates 1 proposed move's K*N lags in parallel across 2 warps, maintains exact SMEM hist[512]
// for O(1) exact (M, C, E) tracking on EVERY accepted move, and uses 256-entry fixed-point exp_lut
// (ZERO floating-point operations anywhere in kernel).
extern "C" __global__ void p70_pt_sa_kernel(
    int K, int N,
    int n_steps,
    int w_energy,
    int conflict_tm,                             // >0 => cold rungs (rep&15)<4 use 65% WalkSAT conflict-directed moves
    const long long* __restrict__ in_pen_lut,    // [512]
    const unsigned int* __restrict__ in_exp_lut, // [256] round((2^32 - 1) * exp(-u / 16))
    const long long* __restrict__ rep_beta_q16,  // [n_rep] fixed-point beta = round(65536 / T) (0 => greedy T=0)
    unsigned char* __restrict__ cur_seqs,        // [n_rep * K * N]
    unsigned char* __restrict__ best_seqs,       // [n_rep * K * N]
    int* __restrict__ best_M,                    // [n_rep]
    int* __restrict__ best_C,                    // [n_rep]
    long long* __restrict__ best_E,              // [n_rep]
    long long* __restrict__ out_cur_pot,         // [n_rep]
    unsigned long long* __restrict__ rng_states  // [n_rep]
) {
    extern __shared__ unsigned char smem[];
    int rep = blockIdx.x;
    int tid = threadIdx.x;
    int bdim = blockDim.x; // 64 threads (2 warps)
    int kn = K * N;
    int n_auto = K * (N - 1);
    int n_pairs = (K * (K - 1)) / 2;
    int n_cross_lags = 2 * N - 1;
    int total_ev = n_auto + n_pairs * n_cross_lags;

    // 8-byte aligned SMEM layout
    long long* pen_lut = (long long*)smem;                      // 512 * 8 B = 4096 B
    long long* s_warp_dpen = pen_lut + 512;                     // 4 * 8 B
    long long* s_warp_dE = s_warp_dpen + 4;                     // 4 * 8 B
    unsigned int* exp_lut = (unsigned int*)(s_warp_dE + 4);     // 256 * 4 B = 1024 B
    int* hist = (int*)(exp_lut + 256);                          // 512 * 4 B = 2048 B
    short* R_re = (short*)(hist + 512);                         // total_ev * 2 B
    short* R_im = R_re + total_ev;                              // total_ev * 2 B
    short* S_re = R_im + total_ev;                              // (N - 1) * 2 B
    short* S_im = S_re + (N - 1);                               // (N - 1) * 2 B
    unsigned char* seq = (unsigned char*)(S_im + (N - 1));      // K * N B

    for (int i = tid; i < 512; i += bdim) {
        pen_lut[i] = in_pen_lut[i];
        hist[i] = 0;
    }
    for (int i = tid; i < 256; i += bdim) {
        exp_lut[i] = in_exp_lut[i];
    }
    for (int i = tid; i < kn; i += bdim) {
        seq[i] = cur_seqs[rep * kn + i];
    }
    __syncthreads();

    recompute_tables_smem(K, N, seq, R_re, R_im, S_re, S_im);

    // Initialize exact hist[512], cur_M, cur_C, cur_E, cur_pot in parallel
    long long loc_E = 0;
    long long loc_pen = 0;
    int loc_max = 0;
    for (int idx = tid; idx < total_ev; idx += bdim) {
        long long sq = sq_norm((int)R_re[idx], (int)R_im[idx]);
        int bkt = (sq >= 511LL) ? 511 : (int)sq;
        atomicAdd(&hist[bkt], 1);
        loc_E += sq;
        loc_pen += lut_penalty(sq, pen_lut);
        if ((int)sq > loc_max) loc_max = (int)sq;
    }
    // Warp reduce loc_E, loc_pen, loc_max (bdim == 64 -> 2 warps)
    int lane = tid & 31;
    int warp = tid >> 5;
    for (int off = 16; off > 0; off >>= 1) {
        loc_E += __shfl_down_sync(0xFFFFFFFFu, loc_E, off);
        loc_pen += __shfl_down_sync(0xFFFFFFFFu, loc_pen, off);
        int om = __shfl_down_sync(0xFFFFFFFFu, loc_max, off);
        if (om > loc_max) loc_max = om;
    }
    if (lane == 0) {
        s_warp_dE[warp] = loc_E;
        s_warp_dpen[warp] = loc_pen;
        s_warp_dE[2 + warp] = (long long)loc_max;
    }
    __syncthreads();

    __shared__ int s_cur_M;
    __shared__ int s_cur_C;
    __shared__ long long s_cur_E;
    __shared__ long long s_cur_pot;
    __shared__ int s_best_M;
    __shared__ int s_best_C;
    __shared__ long long s_best_E;
    __shared__ unsigned long long s_rng;
    __shared__ int s_mk, s_mt, s_mnp, s_dr, s_di;
    __shared__ int s_accept;
    __shared__ int s_new_best;
    __shared__ int s_max_nsq;
    __shared__ int s_hot_eidx;

    long long beta_q16 = rep_beta_q16[rep];
    int n_warps = bdim >> 5;
    int is_cold_walksat = (conflict_tm > 0 && ((rep & 15) < 4)) ? 1 : 0;

    if (tid == 0) {
        s_hot_eidx = -1;
        long long totE = 0, totPen = 0;
        int initM = 0;
        for (int w = 0; w < n_warps; ++w) {
            totE += s_warp_dE[w];
            totPen += s_warp_dpen[w];
            if ((int)s_warp_dE[2 + w] > initM) initM = (int)s_warp_dE[2 + w];
        }
        s_cur_M = initM;
        s_cur_C = (hist[511] == 0 && initM < 511) ? hist[initM] : 1;
        s_cur_E = totE;
        s_cur_pot = totPen + (long long)w_energy * totE;
        s_best_M = best_M[rep];
        s_best_C = best_C[rep];
        s_best_E = best_E[rep];
        s_rng = rng_states[rep];
        s_new_best = 0;
        if (hist[511] == 0 &&
            (s_best_M <= 0 || initM < s_best_M ||
             (initM == s_best_M && (s_cur_C < s_best_C || (s_cur_C == s_best_C && totE < s_best_E))))) {
            s_best_M = initM;
            s_best_C = s_cur_C;
            s_best_E = totE;
            s_new_best = 1;
        }
    }
    __syncthreads();
    if (s_new_best) {
        for (int i = tid; i < kn; i += bdim) best_seqs[rep * kn + i] = seq[i];
        __syncthreads();
    }

    int total_cross = (K - 1) * N;
    int n_cells = K * N;

    for (int step = 0; step < n_steps; ++step) {
        if (tid == 0) {
            unsigned long long r = splitmix64_next(s_rng);
            int mk = -1;
            int mt = -1;
            if (is_cold_walksat && ((r >> 48) % 100ULL) < 65ULL && s_cur_M > conflict_tm) {
                int eidx = s_hot_eidx;
                if (eidx < 0 || eidx >= total_ev ||
                    sq_norm((int)R_re[eidx], (int)R_im[eidx]) <= (long long)conflict_tm) {
                    int start_e = (int)((r >> 8) % (unsigned long long)total_ev);
                    int stride_e = 1 + (int)((r >> 20) % 17ULL);
                    eidx = -1;
                    for (int p = 0; p < 64; ++p) {
                        int cand_e = (start_e + p * stride_e) % total_ev;
                        if (sq_norm((int)R_re[cand_e], (int)R_im[cand_e]) > (long long)conflict_tm) {
                            eidx = cand_e;
                            break;
                        }
                    }
                    s_hot_eidx = eidx;
                }
                if (eidx >= 0) {
                    unsigned long long r2 = splitmix64_next(s_rng);
                    if (eidx < n_auto) {
                        int a = eidx / (N - 1);
                        int s = (eidx % (N - 1)) + 1;
                        int u = (int)(r2 % (unsigned long long)(N - s));
                        mk = a;
                        mt = ((r2 >> 32) & 1ULL) ? (u + s) : u;
                    } else {
                        int rem = eidx - n_auto;
                        int p_idx = rem / n_cross_lags;
                        int tau = (rem % n_cross_lags) - (N - 1);
                        int a = 0;
                        int rem_p = p_idx;
                        while (rem_p >= (K - 1 - a)) { rem_p -= (K - 1 - a); a++; }
                        int b = a + 1 + rem_p;
                        int lo = (tau < 0) ? (-tau) : 0;
                        int hi = (tau > 0) ? (N - tau) : N;
                        int span = hi - lo;
                        int u = lo + (int)(r2 % (unsigned long long)span);
                        if ((r2 >> 32) & 1ULL) {
                            mk = a;
                            mt = u + tau;
                        } else {
                            mk = b;
                            mt = u;
                        }
                    }
                }
            }
            if (mk < 0) {
                int cell = (int)(r % (unsigned long long)n_cells);
                mk = cell / N;
                mt = cell % N;
            }
            int off = 1 + (int)((r >> 24) % 3ULL);
            int old_p = (int)seq[mk * N + mt];
            int new_p = (old_p + off) & 3;
            s_mk = mk;
            s_mt = mt;
            s_mnp = new_p;
            s_dr = (int)c_re[new_p] - (int)c_re[old_p];
            s_di = (int)c_im[new_p] - (int)c_im[old_p];
            s_max_nsq = 0;
            s_new_best = 0;
        }
        __syncthreads();

        int k = s_mk;
        int t = s_mt;
        int dr = s_dr;
        int di = s_di;
        const unsigned char* row_k = seq + k * N;
        int auto_base = k * (N - 1);

        long long my_dpen = 0;
        long long my_dE = 0;

        // 1. Auto lags s = 1..N-1 in parallel
        for (int s = 1 + tid; s < N; s += bdim) {
            int dR_re = 0;
            int dR_im = 0;
            if (t >= s) {
                int p_lo = (int)row_k[t - s];
                int xr = (int)c_re[p_lo];
                int xi = (int)c_im[p_lo];
                dR_re += dr * xr + di * xi;
                dR_im += di * xr - dr * xi;
            }
            if (t + s < N) {
                int p_hi = (int)row_k[t + s];
                int xr = (int)c_re[p_hi];
                int xi = (int)c_im[p_hi];
                dR_re += xr * dr + xi * di;
                dR_im += xi * dr - xr * di;
            }
            if (dR_re != 0 || dR_im != 0) {
                int eidx = auto_base + (s - 1);
                int ore = (int)R_re[eidx];
                int oim = (int)R_im[eidx];
                long long osq = sq_norm(ore, oim);
                long long nsq = sq_norm(ore + dR_re, oim + dR_im);
                my_dpen += lut_penalty(nsq, pen_lut) - lut_penalty(osq, pen_lut);
                int sre = (int)S_re[s - 1];
                int sim = (int)S_im[s - 1];
                my_dE += sq_norm(sre + dR_re, sim + dR_im) - sq_norm(sre, sim);
            }
        }

        // 2. Cross lags (K - 1) * N in parallel
        for (int idx = tid; idx < total_cross; idx += bdim) {
            int bi_ord = idx / N;
            int u = idx % N;
            int b = (bi_ord < k) ? bi_ord : (bi_ord + 1);
            int pb = (int)seq[b * N + u];
            int br = (int)c_re[pb];
            int bi = (int)c_im[pb];
            int eidx, dR_re, dR_im;
            if (k < b) {
                int p_idx = pair_index(K, k, b);
                eidx = n_auto + p_idx * n_cross_lags + (N - 1) + (t - u);
                dR_re = dr * br + di * bi;
                dR_im = di * br - dr * bi;
            } else {
                int p_idx = pair_index(K, b, k);
                eidx = n_auto + p_idx * n_cross_lags + (N - 1) + (u - t);
                dR_re = br * dr + bi * di;
                dR_im = bi * dr - br * di;
            }
            int ore = (int)R_re[eidx];
            int oim = (int)R_im[eidx];
            long long osq = sq_norm(ore, oim);
            long long nsq = sq_norm(ore + dR_re, oim + dR_im);
            my_dpen += lut_penalty(nsq, pen_lut) - lut_penalty(osq, pen_lut);
        }

        // Fast warp shuffle + 2-warp reduction
        for (int off = 16; off > 0; off >>= 1) {
            my_dpen += __shfl_down_sync(0xFFFFFFFFu, my_dpen, off);
            my_dE += __shfl_down_sync(0xFFFFFFFFu, my_dE, off);
        }
        if (lane == 0) {
            s_warp_dpen[warp] = my_dpen;
            s_warp_dE[warp] = my_dE;
        }
        __syncthreads();

        if (tid == 0) {
            long long tot_dpen = 0;
            long long tot_dE = 0;
            for (int w = 0; w < n_warps; ++w) {
                tot_dpen += s_warp_dpen[w];
                tot_dE += s_warp_dE[w];
            }
            long long d_pot = tot_dpen + (long long)w_energy * tot_dE;
            int acc = 0;
            if (d_pot <= 0LL) {
                acc = 1;
            } else if (beta_q16 > 0LL) {
                // Exact fixed-point x = d_pot / T; exp_lut indexed by u = floor(16 * x) in [0, 255]
                // beta_q24 = round(2^24 / T) => (d_pot * beta_q24) >> 12 = round(4096 * x) = (u << 8) | frac
                if (d_pot < (1LL << 34)) {
                    long long x_q12 = (d_pot * beta_q16) >> 12;
                    long long u = x_q12 >> 8;
                    if (u < 255LL) {
                        unsigned int frac = (unsigned int)(x_q12 & 255LL);
                        unsigned int p0 = exp_lut[(int)u];
                        unsigned int p1 = exp_lut[(int)u + 1];
                        unsigned int prob = p0 - (unsigned int)(((unsigned long long)(p0 - p1) * (unsigned long long)frac) >> 8);
                        unsigned int r32 = (unsigned int)(splitmix64_next(s_rng) >> 32);
                        if (r32 <= prob) acc = 1;
                    }
                }
            }
            s_accept = acc;
            if (acc) {
                s_cur_E += tot_dE;
                s_cur_pot += d_pot;
            }
        }
        __syncthreads();

        if (s_accept) {
            int my_max_nsq = 0;
            for (int s = 1 + tid; s < N; s += bdim) {
                int dR_re = 0;
                int dR_im = 0;
                if (t >= s) {
                    int p_lo = (int)row_k[t - s];
                    int xr = (int)c_re[p_lo];
                    int xi = (int)c_im[p_lo];
                    dR_re += dr * xr + di * xi;
                    dR_im += di * xr - dr * xi;
                }
                if (t + s < N) {
                    int p_hi = (int)row_k[t + s];
                    int xr = (int)c_re[p_hi];
                    int xi = (int)c_im[p_hi];
                    dR_re += xr * dr + xi * di;
                    dR_im += xi * dr - xr * di;
                }
                if (dR_re != 0 || dR_im != 0) {
                    int eidx = auto_base + (s - 1);
                    int ore = (int)R_re[eidx];
                    int oim = (int)R_im[eidx];
                    int nre = ore + dR_re;
                    int nim = oim + dR_im;
                    long long osq = sq_norm(ore, oim);
                    long long nsq = sq_norm(nre, nim);
                    R_re[eidx] = (short)nre;
                    R_im[eidx] = (short)nim;
                    S_re[s - 1] = (short)((int)S_re[s - 1] + dR_re);
                    S_im[s - 1] = (short)((int)S_im[s - 1] + dR_im);
                    int ob = (osq >= 511LL) ? 511 : (int)osq;
                    int nb = (nsq >= 511LL) ? 511 : (int)nsq;
                    if (ob != nb) {
                        atomicAdd(&hist[ob], -1);
                        atomicAdd(&hist[nb], 1);
                    }
                    if ((int)nsq > my_max_nsq) my_max_nsq = (int)nsq;
                    if (is_cold_walksat && nsq > (long long)conflict_tm) s_hot_eidx = eidx;
                }
            }

            for (int idx = tid; idx < total_cross; idx += bdim) {
                int bi_ord = idx / N;
                int u = idx % N;
                int b = (bi_ord < k) ? bi_ord : (bi_ord + 1);
                int pb = (int)seq[b * N + u];
                int br = (int)c_re[pb];
                int bi = (int)c_im[pb];
                int eidx, dR_re, dR_im;
                if (k < b) {
                    int p_idx = pair_index(K, k, b);
                    eidx = n_auto + p_idx * n_cross_lags + (N - 1) + (t - u);
                    dR_re = dr * br + di * bi;
                    dR_im = di * br - dr * bi;
                } else {
                    int p_idx = pair_index(K, b, k);
                    eidx = n_auto + p_idx * n_cross_lags + (N - 1) + (u - t);
                    dR_re = br * dr + bi * di;
                    dR_im = bi * dr - br * di;
                }
                int ore = (int)R_re[eidx];
                int oim = (int)R_im[eidx];
                int nre = ore + dR_re;
                int nim = oim + dR_im;
                long long osq = sq_norm(ore, oim);
                long long nsq = sq_norm(nre, nim);
                R_re[eidx] = (short)nre;
                R_im[eidx] = (short)nim;
                int ob = (osq >= 511LL) ? 511 : (int)osq;
                int nb = (nsq >= 511LL) ? 511 : (int)nsq;
                if (ob != nb) {
                    atomicAdd(&hist[ob], -1);
                    atomicAdd(&hist[nb], 1);
                }
                if ((int)nsq > my_max_nsq) my_max_nsq = (int)nsq;
                if (is_cold_walksat && nsq > (long long)conflict_tm) s_hot_eidx = eidx;
            }

            for (int off = 16; off > 0; off >>= 1) {
                int om = __shfl_down_sync(0xFFFFFFFFu, my_max_nsq, off);
                if (om > my_max_nsq) my_max_nsq = om;
            }
            if (lane == 0) {
                atomicMax(&s_max_nsq, my_max_nsq);
            }
            __syncthreads();

            if (tid == 0) {
                seq[k * N + t] = (unsigned char)s_mnp;
                if (hist[511] == 0) {
                    int cm = s_cur_M;
                    if (s_max_nsq > cm) cm = s_max_nsq;
                    if (cm >= 511) cm = 510;
                    while (cm > 0 && hist[cm] == 0) cm--;
                    int cc = hist[cm];
                    s_cur_M = cm;
                    s_cur_C = cc;
                    long long ce = s_cur_E;
                    if (s_best_M <= 0 || cm < s_best_M ||
                        (cm == s_best_M && (cc < s_best_C || (cc == s_best_C && ce < s_best_E)))) {
                        s_best_M = cm;
                        s_best_C = cc;
                        s_best_E = ce;
                        s_new_best = 1;
                    }
                } else {
                    s_cur_M = 511;
                }
            }
            __syncthreads();
            if (s_new_best) {
                for (int i = tid; i < kn; i += bdim) best_seqs[rep * kn + i] = seq[i];
                __syncthreads();
            }
        }
    }

    for (int i = tid; i < kn; i += bdim) {
        cur_seqs[rep * kn + i] = seq[i];
    }
    if (tid == 0) {
        best_M[rep] = s_best_M;
        best_C[rep] = s_best_C;
        best_E[rep] = s_best_E;
        out_cur_pot[rep] = s_cur_pot;
        rng_states[rep] = s_rng;
    }
}

// Weighted exact O(K*N) single-symbol move delta evaluator (Lagrangian multipliers ev_w[eidx]).
__device__ void eval_weighted_move_delta(
    int K, int N, int target_m, int w_hinge2, int w_hinge1, int w_tie, int w_energy,
    int k, int t, int new_p,
    const unsigned char* __restrict__ seq,
    const short* __restrict__ R_re,
    const short* __restrict__ R_im,
    const short* __restrict__ S_re,
    const short* __restrict__ S_im,
    const unsigned short* __restrict__ ev_w,
    long long &out_d_pot,
    int &out_d_above,
    long long &out_d_E
) {
    int old_p = (int)seq[k * N + t];
    int dr = (int)c_re[new_p] - (int)c_re[old_p];
    int di = (int)c_im[new_p] - (int)c_im[old_p];
    int n_auto = K * (N - 1);
    int n_cross_lags = 2 * N - 1;

    long long d_pen = 0;
    long long d_E = 0;
    int d_above = 0;

    const unsigned char* row_k = seq + k * N;
    int auto_base = k * (N - 1);
    for (int s = 1; s < N; ++s) {
        int dR_re = 0;
        int dR_im = 0;
        if (t >= s) {
            int p_lo = (int)row_k[t - s];
            int xr = (int)c_re[p_lo];
            int xi = (int)c_im[p_lo];
            dR_re += dr * xr + di * xi;
            dR_im += di * xr - dr * xi;
        }
        if (t + s < N) {
            int p_hi = (int)row_k[t + s];
            int xr = (int)c_re[p_hi];
            int xi = (int)c_im[p_hi];
            dR_re += xr * dr + xi * di;
            dR_im += xi * dr - xr * di;
        }
        if (dR_re != 0 || dR_im != 0) {
            int eidx = auto_base + (s - 1);
            int ore = (int)R_re[eidx];
            int oim = (int)R_im[eidx];
            long long osq = sq_norm(ore, oim);
            long long nsq = sq_norm(ore + dR_re, oim + dR_im);
            long long w = (long long)ev_w[eidx];
            d_pen += w * (event_penalty(nsq, target_m, w_hinge2, w_hinge1, w_tie)
                        - event_penalty(osq, target_m, w_hinge2, w_hinge1, w_tie));
            if (nsq > (long long)target_m) d_above++;
            if (osq > (long long)target_m) d_above--;
            if (w_energy != 0) {
                int sre = (int)S_re[s - 1];
                int sim = (int)S_im[s - 1];
                d_E += sq_norm(sre + dR_re, sim + dR_im) - sq_norm(sre, sim);
            }
        }
    }

    for (int b = 0; b < K; ++b) {
        if (b == k) continue;
        const unsigned char* row_b = seq + b * N;
        if (k < b) {
            int p_idx = pair_index(K, k, b);
            int c_base = n_auto + p_idx * n_cross_lags + (N - 1);
            for (int u = 0; u < N; ++u) {
                int pb = (int)row_b[u];
                int br = (int)c_re[pb];
                int bi = (int)c_im[pb];
                int dR_re = dr * br + di * bi;
                int dR_im = di * br - dr * bi;
                int eidx = c_base + (t - u);
                int ore = (int)R_re[eidx];
                int oim = (int)R_im[eidx];
                long long osq = sq_norm(ore, oim);
                long long nsq = sq_norm(ore + dR_re, oim + dR_im);
                long long w = (long long)ev_w[eidx];
                d_pen += w * (event_penalty(nsq, target_m, w_hinge2, w_hinge1, w_tie)
                            - event_penalty(osq, target_m, w_hinge2, w_hinge1, w_tie));
                if (nsq > (long long)target_m) d_above++;
                if (osq > (long long)target_m) d_above--;
            }
        } else {
            int p_idx = pair_index(K, b, k);
            int c_base = n_auto + p_idx * n_cross_lags + (N - 1);
            for (int v = 0; v < N; ++v) {
                int pb = (int)row_b[v];
                int br = (int)c_re[pb];
                int bi = (int)c_im[pb];
                int dR_re = br * dr + bi * di;
                int dR_im = bi * dr - br * di;
                int eidx = c_base + (v - t);
                int ore = (int)R_re[eidx];
                int oim = (int)R_im[eidx];
                long long osq = sq_norm(ore, oim);
                long long nsq = sq_norm(ore + dR_re, oim + dR_im);
                long long w = (long long)ev_w[eidx];
                d_pen += w * (event_penalty(nsq, target_m, w_hinge2, w_hinge1, w_tie)
                            - event_penalty(osq, target_m, w_hinge2, w_hinge1, w_tie));
                if (nsq > (long long)target_m) d_above++;
                if (osq > (long long)target_m) d_above--;
            }
        }
    }

    out_d_pot = d_pen + (long long)w_energy * d_E;
    out_d_above = d_above;
    out_d_E = d_E;
}

// Kernel 4: Dynamic Lagrangian Event-Weighting Tabu (PAWS / Breakout Local Search) in SMEM.
// Breaks static-weight minimax deadlocks by dynamically incrementing ev_w[e] on stubborn
// violating/peak events whenever a local minimum (best d_pot >= 0) is reached, with periodic decay.
extern "C" __global__ void p70_lagrangian_tabu_kernel(
    int K, int N,
    int n_steps,
    int init_target_m,
    int mode_polish_ce,
    int tabu_tenure_base,
    int smooth_period,
    int kick_stagnation,
    int w_hinge2, int w_hinge1, int w_tie, int w_energy,
    unsigned char* __restrict__ cur_seqs,
    unsigned char* __restrict__ best_seqs,
    int* __restrict__ best_M,
    int* __restrict__ best_C,
    long long* __restrict__ best_E,
    int* __restrict__ rep_target_m,
    unsigned long long* __restrict__ rng_states
) {
    extern __shared__ unsigned char smem[];
    int rep = blockIdx.x;
    int tid = threadIdx.x;
    int bdim = blockDim.x;
    int kn = K * N;
    int n_auto = K * (N - 1);
    int n_pairs = (K * (K - 1)) / 2;
    int total_ev = n_auto + n_pairs * (2 * N - 1);

    long long* s_red_ll = (long long*)smem;
    long long* s_mv_score = s_red_ll + bdim;
    int* s_red_i = (int*)(s_mv_score + bdim);
    int* s_mv_idx = s_red_i + 3 * bdim;
    int* s_mv_dabove = s_mv_idx + bdim;
    int* tabu_until = s_mv_dabove + bdim;
    short* R_re = (short*)(tabu_until + kn);
    short* R_im = R_re + total_ev;
    short* S_re = R_im + total_ev;
    short* S_im = S_re + (N - 1);
    unsigned short* ev_w = (unsigned short*)(S_im + (N - 1));
    unsigned char* seq = (unsigned char*)(ev_w + total_ev);

    for (int i = tid; i < kn; i += bdim) {
        seq[i] = cur_seqs[rep * kn + i];
        tabu_until[i] = 0;
    }
    for (int i = tid; i < total_ev; i += bdim) {
        ev_w[i] = 1;
    }
    __syncthreads();

    recompute_tables_smem(K, N, seq, R_re, R_im, S_re, S_im);

    __shared__ int s_target_m;
    __shared__ int s_cur_M;
    __shared__ int s_cur_C;
    __shared__ int s_cur_above;
    __shared__ long long s_cur_E;
    __shared__ int s_best_M;
    __shared__ int s_best_C;
    __shared__ long long s_best_E;
    __shared__ int s_stagnation;
    __shared__ int s_lm_count;
    __shared__ int s_chosen_mv;
    __shared__ long long s_chosen_dpot;
    __shared__ int s_kick_k1, s_kick_t1, s_kick_p1;
    __shared__ int s_kick_k2, s_kick_t2, s_kick_p2;
    __shared__ unsigned long long s_rng;

    if (tid == 0) {
        int tm = rep_target_m[rep];
        s_target_m = (tm > 0) ? tm : init_target_m;
        s_best_M = best_M[rep];
        s_best_C = best_C[rep];
        s_best_E = best_E[rep];
        s_stagnation = 0;
        s_lm_count = 0;
        s_rng = rng_states[rep];
    }
    __syncthreads();

    int init_M = 0, init_C = 0, init_ab = 0;
    long long init_E = 0;
    reduce_exact_score_smem(K, N, s_target_m, R_re, R_im, s_red_i, s_red_ll, init_M, init_C, init_E, init_ab);
    if (tid == 0) {
        s_cur_M = init_M;
        s_cur_C = init_C;
        s_cur_E = init_E;
        s_cur_above = init_ab;
        if (s_best_M <= 0 || init_M < s_best_M ||
            (init_M == s_best_M && (init_C < s_best_C || (init_C == s_best_C && init_E < s_best_E)))) {
            s_best_M = init_M;
            s_best_C = init_C;
            s_best_E = init_E;
            for (int i = 0; i < kn; ++i) best_seqs[rep * kn + i] = seq[i];
        }
        if (!mode_polish_ce && init_M <= s_target_m) {
            s_target_m = prev_s2s_dev(init_M);
        }
    }
    __syncthreads();
    if (!mode_polish_ce && init_M <= init_target_m) {
        reduce_exact_score_smem(K, N, s_target_m, R_re, R_im, s_red_i, s_red_ll, init_M, init_C, init_E, init_ab);
        if (tid == 0) s_cur_above = init_ab;
        __syncthreads();
    }

    int n_moves_total = kn * 3;
    unsigned long long thr_rng = s_rng ^ ((unsigned long long)(tid + 1) * 0x9e3779b97f4a7c15ULL);
    splitmix64_next(thr_rng);

    for (int step = 1; step <= n_steps; ++step) {
        int tm = s_target_m;
        int cur_ab = s_cur_above;
        long long my_best_sc = (1LL << 60);
        long long my_best_dpot = (1LL << 60);
        int my_best_mv = -1;
        int my_best_dab = 0;

        for (int mv = tid; mv < n_moves_total; mv += bdim) {
            int cell = mv / 3;
            int off = (mv % 3) + 1;
            int k = cell / N;
            int t = cell % N;
            int old_p = (int)seq[k * N + t];
            int new_p = (old_p + off) & 3;

            long long d_pot = 0;
            int d_ab = 0;
            long long d_E = 0;
            eval_weighted_move_delta(
                K, N, tm, w_hinge2, w_hinge1, w_tie, w_energy,
                k, t, new_p, seq, R_re, R_im, S_re, S_im, ev_w,
                d_pot, d_ab, d_E
            );

            int is_tabu = (tabu_until[k * N + t] > step);
            int aspiration = (cur_ab > 0 && cur_ab + d_ab == 0);
            if (is_tabu && !aspiration) continue;

            unsigned long long r = splitmix64_next(thr_rng);
            long long eff_sc = (d_pot << 8) | (long long)((r >> 32) & 0xFFULL);
            if (eff_sc < my_best_sc) {
                my_best_sc = eff_sc;
                my_best_dpot = d_pot;
                my_best_mv = mv;
                my_best_dab = d_ab;
            }
        }

        s_mv_score[tid] = my_best_sc;
        s_red_ll[tid] = my_best_dpot;
        s_mv_idx[tid] = my_best_mv;
        s_mv_dabove[tid] = my_best_dab;
        __syncthreads();

        for (int stride = bdim >> 1; stride > 0; stride >>= 1) {
            if (tid < stride) {
                if (s_mv_score[tid + stride] < s_mv_score[tid]) {
                    s_mv_score[tid] = s_mv_score[tid + stride];
                    s_red_ll[tid] = s_red_ll[tid + stride];
                    s_mv_idx[tid] = s_mv_idx[tid + stride];
                    s_mv_dabove[tid] = s_mv_dabove[tid + stride];
                }
            }
            __syncthreads();
        }

        if (tid == 0) {
            s_chosen_mv = s_mv_idx[0];
            s_chosen_dpot = s_red_ll[0];
            if (s_chosen_mv >= 0) s_cur_above += s_mv_dabove[0];
        }
        __syncthreads();

        // Lagrangian Dual Ascent on local minimum (no strictly improving move exists!):
        // Increment weights on stubborn violating/peak events and periodically smooth!
        if (s_chosen_dpot >= 0LL) {
            int lm = 0;
            if (tid == 0) {
                s_lm_count++;
                lm = s_lm_count;
            }
            __syncthreads();
            int cur_m_snap = s_cur_M;
            int tm_snap = s_target_m;
            int do_smooth = (smooth_period > 0 && (s_lm_count % smooth_period) == 0);
            for (int idx = tid; idx < total_ev; idx += bdim) {
                long long sq = sq_norm((int)R_re[idx], (int)R_im[idx]);
                unsigned short w = ev_w[idx];
                if (sq > (long long)tm_snap) {
                    unsigned short inc = (sq >= (long long)cur_m_snap) ? 2 : 1;
                    w = (w + inc > 64) ? 64 : (unsigned short)(w + inc);
                } else if (mode_polish_ce && sq == (long long)tm_snap) {
                    w = (w + 1 > 32) ? 32 : (unsigned short)(w + 1);
                }
                if (do_smooth && w > 1) {
                    w = (unsigned short)(w - 1);
                }
                ev_w[idx] = w;
            }
            (void)lm;
            __syncthreads();
        }

        int chosen = s_chosen_mv;
        if (chosen >= 0) {
            int cell = chosen / 3;
            int off = (chosen % 3) + 1;
            int k = cell / N;
            int t = cell % N;
            int new_p = ((int)seq[k * N + t] + off) & 3;
            apply_single_move_smem(K, N, k, t, new_p, seq, R_re, R_im, S_re, S_im);
            if (tid == 0) {
                unsigned long long r = splitmix64_next(s_rng);
                int tenure = tabu_tenure_base + (int)(r % (unsigned long long)(tabu_tenure_base / 2 + 3));
                tabu_until[k * N + t] = step + tenure;
            }
            __syncthreads();
        }

        // Exact (M, C, E) check every step
        int cM = 0, cC = 0, cAb = 0;
        long long cE = 0;
        reduce_exact_score_smem(K, N, s_target_m, R_re, R_im, s_red_i, s_red_ll, cM, cC, cE, cAb);
        int dropped = 0;
        if (tid == 0) {
            s_cur_M = cM;
            s_cur_C = cC;
            s_cur_E = cE;
            s_cur_above = cAb;
            int improved = (cM < s_best_M) ||
                           (cM == s_best_M && (cC < s_best_C || (cC == s_best_C && cE < s_best_E)));
            if (improved) {
                s_best_M = cM;
                s_best_C = cC;
                s_best_E = cE;
                s_stagnation = 0;
                for (int i = 0; i < kn; ++i) best_seqs[rep * kn + i] = seq[i];
            } else {
                s_stagnation++;
            }
            if (!mode_polish_ce && cM <= s_target_m) {
                s_target_m = prev_s2s_dev(cM);
                s_stagnation = 0;
                dropped = 1;
            }
        }
        __syncthreads();

        if (!mode_polish_ce && cM <= tm) {
            for (int idx = tid; idx < total_ev; idx += bdim) ev_w[idx] = 1;
            __syncthreads();
            reduce_exact_score_smem(K, N, s_target_m, R_re, R_im, s_red_i, s_red_ll, cM, cC, cE, cAb);
            if (tid == 0) s_cur_above = cAb;
            __syncthreads();
        }
        (void)dropped;

        // Active-peak guided 2-opt kick + weight halving on prolonged stagnation
        if (kick_stagnation > 0 && s_stagnation >= kick_stagnation) {
            if (tid == 0) {
                s_stagnation = 0;
                unsigned long long r1 = splitmix64_next(s_rng);
                int bad_k1 = (int)(r1 % (unsigned long long)K);
                int bad_k2 = (int)((r1 >> 8) % (unsigned long long)K);
                int start_ev = (int)((r1 >> 16) % (unsigned long long)total_ev);
                for (int probe = 0; probe < total_ev; ++probe) {
                    int eidx = (start_ev + probe) % total_ev;
                    int sq = (int)R_re[eidx] * (int)R_re[eidx] + (int)R_im[eidx] * (int)R_im[eidx];
                    if (sq >= s_cur_M) {
                        if (eidx < n_auto) {
                            bad_k1 = eidx / (N - 1);
                            bad_k2 = bad_k1;
                        } else {
                            int rem = eidx - n_auto;
                            int p_idx = rem / (2 * N - 1);
                            int a = 0;
                            while (p_idx >= (K - 1 - a)) { p_idx -= (K - 1 - a); a++; }
                            bad_k1 = a;
                            bad_k2 = a + 1 + p_idx;
                        }
                        break;
                    }
                }
                unsigned long long r2 = splitmix64_next(s_rng);
                s_kick_k1 = bad_k1;
                s_kick_t1 = (int)(r2 % (unsigned long long)N);
                s_kick_p1 = ((int)seq[s_kick_k1 * N + s_kick_t1] + 1 + (int)((r2 >> 16) % 3ULL)) & 3;
                unsigned long long r3 = splitmix64_next(s_rng);
                s_kick_k2 = bad_k2;
                s_kick_t2 = (int)(r3 % (unsigned long long)N);
                s_kick_p2 = ((int)seq[s_kick_k2 * N + s_kick_t2] + 1 + (int)((r3 >> 16) % 3ULL)) & 3;
            }
            __syncthreads();
            apply_single_move_smem(K, N, s_kick_k1, s_kick_t1, s_kick_p1, seq, R_re, R_im, S_re, S_im);
            apply_single_move_smem(K, N, s_kick_k2, s_kick_t2, s_kick_p2, seq, R_re, R_im, S_re, S_im);
            for (int idx = tid; idx < total_ev; idx += bdim) {
                unsigned short w = ev_w[idx];
                ev_w[idx] = (w > 2) ? (unsigned short)(w >> 1) : 1;
            }
            __syncthreads();
            reduce_exact_score_smem(K, N, s_target_m, R_re, R_im, s_red_i, s_red_ll, cM, cC, cE, cAb);
            if (tid == 0) {
                s_cur_M = cM;
                s_cur_C = cC;
                s_cur_E = cE;
                s_cur_above = cAb;
            }
            __syncthreads();
        }
    }

    for (int i = tid; i < kn; i += bdim) {
        cur_seqs[rep * kn + i] = seq[i];
    }
    if (tid == 0) {
        best_M[rep] = s_best_M;
        best_C[rep] = s_best_C;
        best_E[rep] = s_best_E;
        rep_target_m[rep] = s_target_m;
        rng_states[rep] = s_rng;
    }
}


// Exact O(K*N) weighted single-symbol move delta evaluator using SMEM pen_lut[512] (ZERO floats!).
__device__ void eval_weighted_move_delta(
    int K, int N, int target_m, int w_energy,
    int k, int t, int new_p,
    const unsigned char* __restrict__ seq,
    const short* __restrict__ R_re,
    const short* __restrict__ R_im,
    const unsigned short* __restrict__ W_ev,
    const long long* __restrict__ pen_lut,
    const short* __restrict__ S_re,
    const short* __restrict__ S_im,
    long long &out_d_pot,
    int &out_d_above,
    long long &out_d_E
) {
    int old_p = (int)seq[k * N + t];
    int dr = (int)c_re[new_p] - (int)c_re[old_p];
    int di = (int)c_im[new_p] - (int)c_im[old_p];
    int n_auto = K * (N - 1);
    int n_cross_lags = 2 * N - 1;

    long long d_pen = 0;
    long long d_E = 0;
    int d_above = 0;

    const unsigned char* row_k = seq + k * N;
    int auto_base = k * (N - 1);
    for (int s = 1; s < N; ++s) {
        int dR_re = 0;
        int dR_im = 0;
        if (t >= s) {
            int p_lo = (int)row_k[t - s];
            int xr = (int)c_re[p_lo];
            int xi = (int)c_im[p_lo];
            dR_re += dr * xr + di * xi;
            dR_im += di * xr - dr * xi;
        }
        if (t + s < N) {
            int p_hi = (int)row_k[t + s];
            int xr = (int)c_re[p_hi];
            int xi = (int)c_im[p_hi];
            dR_re += xr * dr + xi * di;
            dR_im += xi * dr - xr * di;
        }
        if (dR_re != 0 || dR_im != 0) {
            int eidx = auto_base + (s - 1);
            int ore = (int)R_re[eidx];
            int oim = (int)R_im[eidx];
            long long osq = sq_norm(ore, oim);
            long long nsq = sq_norm(ore + dR_re, oim + dR_im);
            long long w = (long long)W_ev[eidx];
            d_pen += w * (lut_penalty(nsq, pen_lut) - lut_penalty(osq, pen_lut));
            if (nsq > (long long)target_m) d_above++;
            if (osq > (long long)target_m) d_above--;
            int sre = (int)S_re[s - 1];
            int sim = (int)S_im[s - 1];
            d_E += sq_norm(sre + dR_re, sim + dR_im) - sq_norm(sre, sim);
        }
    }

    for (int b = 0; b < K; ++b) {
        if (b == k) continue;
        const unsigned char* row_b = seq + b * N;
        if (k < b) {
            int p_idx = pair_index(K, k, b);
            int c_base = n_auto + p_idx * n_cross_lags + (N - 1);
            for (int u = 0; u < N; ++u) {
                int pb = (int)row_b[u];
                int br = (int)c_re[pb];
                int bi = (int)c_im[pb];
                int dR_re = dr * br + di * bi;
                int dR_im = di * br - dr * bi;
                int eidx = c_base + (t - u);
                int ore = (int)R_re[eidx];
                int oim = (int)R_im[eidx];
                long long osq = sq_norm(ore, oim);
                long long nsq = sq_norm(ore + dR_re, oim + dR_im);
                long long w = (long long)W_ev[eidx];
                d_pen += w * (lut_penalty(nsq, pen_lut) - lut_penalty(osq, pen_lut));
                if (nsq > (long long)target_m) d_above++;
                if (osq > (long long)target_m) d_above--;
            }
        } else {
            int p_idx = pair_index(K, b, k);
            int c_base = n_auto + p_idx * n_cross_lags + (N - 1);
            for (int v = 0; v < N; ++v) {
                int pb = (int)row_b[v];
                int br = (int)c_re[pb];
                int bi = (int)c_im[pb];
                int dR_re = br * dr + bi * di;
                int dR_im = bi * dr - br * di;
                int eidx = c_base + (v - t);
                int ore = (int)R_re[eidx];
                int oim = (int)R_im[eidx];
                long long osq = sq_norm(ore, oim);
                long long nsq = sq_norm(ore + dR_re, oim + dR_im);
                long long w = (long long)W_ev[eidx];
                d_pen += w * (lut_penalty(nsq, pen_lut) - lut_penalty(osq, pen_lut));
                if (nsq > (long long)target_m) d_above++;
                if (osq > (long long)target_m) d_above--;
            }
        }
    }

    out_d_pot = d_pen + (long long)w_energy * d_E;
    out_d_above = d_above;
    out_d_E = d_E;
}

// Kernel 4: Primal-Dual Guided Local Search / PAWS Breakout Tabu with SMEM pen_lut[512] + W[total_ev].
// Supports smooth L_p (p=8..20), exponential, hybrid hinge+L_p, and (C,E) polish with zero floats!
extern "C" __global__ void p70_gls_tabu_kernel(
    int K, int N,
    int n_steps,
    int init_target_m,
    int mode_polish_ce,
    int tabu_tenure_base,
    int decay_period,
    int w_energy,
    const long long* __restrict__ in_pen_lut,   // [512]
    unsigned char* __restrict__ cur_seqs,
    unsigned char* __restrict__ best_seqs,
    int* __restrict__ best_M,
    int* __restrict__ best_C,
    long long* __restrict__ best_E,
    int* __restrict__ rep_target_m,
    unsigned long long* __restrict__ rng_states
) {
    extern __shared__ unsigned char smem[];
    int rep = blockIdx.x;
    int tid = threadIdx.x;
    int bdim = blockDim.x;
    int kn = K * N;
    int n_auto = K * (N - 1);
    int n_pairs = (K * (K - 1)) / 2;
    int total_ev = n_auto + n_pairs * (2 * N - 1);

    long long* pen_lut = (long long*)smem;                          // 512 * 8 B
    long long* s_red_ll = pen_lut + 512;                            // bdim * 8 B
    long long* s_mv_score = s_red_ll + bdim;                        // bdim * 8 B
    int* s_red_i = (int*)(s_mv_score + bdim);                       // 3 * bdim * 4 B
    int* s_mv_idx = s_red_i + 3 * bdim;                             // bdim * 4 B
    int* s_mv_dabove = s_mv_idx + bdim;                             // bdim * 4 B
    int* tabu_until = s_mv_dabove + bdim;                           // K * N * 4 B
    short* R_re = (short*)(tabu_until + kn);                        // total_ev * 2 B
    short* R_im = R_re + total_ev;                                  // total_ev * 2 B
    unsigned short* W_ev = (unsigned short*)(R_im + total_ev);      // total_ev * 2 B
    short* S_re = (short*)(W_ev + total_ev);                        // (N - 1) * 2 B
    short* S_im = S_re + (N - 1);                                   // (N - 1) * 2 B
    unsigned char* seq = (unsigned char*)(S_im + (N - 1));          // K * N B

    for (int i = tid; i < 512; i += bdim) {
        pen_lut[i] = in_pen_lut[i];
    }
    for (int i = tid; i < kn; i += bdim) {
        seq[i] = cur_seqs[rep * kn + i];
        tabu_until[i] = 0;
    }
    for (int e = tid; e < total_ev; e += bdim) {
        W_ev[e] = 8;
    }
    __syncthreads();

    recompute_tables_smem(K, N, seq, R_re, R_im, S_re, S_im);

    __shared__ int s_target_m;
    __shared__ int s_cur_M;
    __shared__ int s_cur_C;
    __shared__ int s_cur_above;
    __shared__ long long s_cur_E;
    __shared__ int s_best_M;
    __shared__ int s_best_C;
    __shared__ long long s_best_E;
    __shared__ int s_chosen_mv;
    __shared__ long long s_chosen_dpot;
    __shared__ int s_bump_count;
    __shared__ int s_do_bump;
    __shared__ int s_do_decay;
    __shared__ int s_do_reset_w;
    __shared__ unsigned long long s_rng;

    if (tid == 0) {
        int tm = rep_target_m[rep];
        s_target_m = (tm > 0) ? tm : init_target_m;
        s_best_M = best_M[rep];
        s_best_C = best_C[rep];
        s_best_E = best_E[rep];
        s_bump_count = 0;
        s_rng = rng_states[rep];
    }
    __syncthreads();

    int init_M = 0, init_C = 0, init_ab = 0;
    long long init_E = 0;
    reduce_exact_score_smem(K, N, s_target_m, R_re, R_im, s_red_i, s_red_ll, init_M, init_C, init_E, init_ab);
    if (tid == 0) {
        s_cur_M = init_M;
        s_cur_C = init_C;
        s_cur_E = init_E;
        s_cur_above = init_ab;
        if (s_best_M <= 0 || init_M < s_best_M ||
            (init_M == s_best_M && (init_C < s_best_C || (init_C == s_best_C && init_E < s_best_E)))) {
            s_best_M = init_M;
            s_best_C = init_C;
            s_best_E = init_E;
            for (int i = 0; i < kn; ++i) best_seqs[rep * kn + i] = seq[i];
        }
        if (!mode_polish_ce && init_M <= s_target_m) {
            s_target_m = prev_s2s_dev(init_M);
        }
    }
    __syncthreads();

    if (!mode_polish_ce && init_M <= init_target_m) {
        reduce_exact_score_smem(K, N, s_target_m, R_re, R_im, s_red_i, s_red_ll, init_M, init_C, init_E, init_ab);
        if (tid == 0) s_cur_above = init_ab;
        __syncthreads();
    }

    int n_moves_total = K * N * 3;
    int rep_tenure = tabu_tenure_base + (rep & 7);
    int rep_decay = (decay_period > 2) ? (decay_period + ((rep >> 3) & 7)) : 8;
    unsigned long long thr_rng = s_rng ^ ((unsigned long long)(tid + 1) * 0x9e3779b97f4a7c15ULL);
    splitmix64_next(thr_rng);

    for (int step = 1; step <= n_steps; ++step) {
        int tm = s_target_m;
        int cur_ab = s_cur_above;
        long long my_best_sc = (1LL << 60);
        long long my_best_dpot = 0;
        int my_best_mv = -1;
        int my_best_dab = 0;

        for (int mv = tid; mv < n_moves_total; mv += bdim) {
            int cell = mv / 3;
            int off = (mv % 3) + 1;
            int k = cell / N;
            int t = cell % N;
            int old_p = (int)seq[k * N + t];
            int new_p = (old_p + off) & 3;

            long long d_pot = 0;
            int d_ab = 0;
            long long d_E = 0;
            eval_weighted_move_delta(
                K, N, tm, w_energy,
                k, t, new_p, seq, R_re, R_im, W_ev, pen_lut, S_re, S_im,
                d_pot, d_ab, d_E
            );

            int is_tabu = (tabu_until[k * N + t] > step);
            int aspiration = (cur_ab > 0 && cur_ab + d_ab == 0);
            if (is_tabu && !aspiration) {
                continue;
            }

            unsigned long long r = splitmix64_next(thr_rng);
            long long eff_sc = (d_pot << 8) | (long long)((r >> 32) & 0xFFULL);
            if (eff_sc < my_best_sc) {
                my_best_sc = eff_sc;
                my_best_dpot = d_pot;
                my_best_mv = mv;
                my_best_dab = d_ab;
            }
        }

        s_mv_score[tid] = my_best_sc;
        s_red_ll[tid] = my_best_dpot;
        s_mv_idx[tid] = my_best_mv;
        s_mv_dabove[tid] = my_best_dab;
        __syncthreads();

        for (int stride = bdim >> 1; stride > 0; stride >>= 1) {
            if (tid < stride) {
                if (s_mv_score[tid + stride] < s_mv_score[tid]) {
                    s_mv_score[tid] = s_mv_score[tid + stride];
                    s_red_ll[tid] = s_red_ll[tid + stride];
                    s_mv_idx[tid] = s_mv_idx[tid + stride];
                    s_mv_dabove[tid] = s_mv_dabove[tid + stride];
                }
            }
            __syncthreads();
        }

        if (tid == 0) {
            s_chosen_mv = s_mv_idx[0];
            s_chosen_dpot = s_red_ll[0];
            s_do_bump = 0;
            s_do_decay = 0;
            s_do_reset_w = 0;
            if (s_chosen_mv < 0 || s_chosen_dpot >= 0LL) {
                s_do_bump = 1;
                s_bump_count++;
                if ((s_bump_count % rep_decay) == 0) {
                    s_do_decay = 1;
                }
            }
        }
        __syncthreads();

        int chosen = s_chosen_mv;
        if (chosen >= 0) {
            int cell = chosen / 3;
            int off = (chosen % 3) + 1;
            int k = cell / N;
            int t = cell % N;
            int new_p = ((int)seq[k * N + t] + off) & 3;
            apply_single_move_smem(K, N, k, t, new_p, seq, R_re, R_im, S_re, S_im);
            if (tid == 0) {
                unsigned long long r = splitmix64_next(s_rng);
                int tenure = rep_tenure + (int)(r % (unsigned long long)(rep_tenure / 2 + 3));
                tabu_until[k * N + t] = step + tenure;
            }
            __syncthreads();
        }

        int cM = 0, cC = 0, cAb = 0;
        long long cE = 0;
        reduce_exact_score_smem(K, N, s_target_m, R_re, R_im, s_red_i, s_red_ll, cM, cC, cE, cAb);
        if (tid == 0) {
            s_cur_M = cM;
            s_cur_C = cC;
            s_cur_E = cE;
            s_cur_above = cAb;
            int improved = (cM < s_best_M) ||
                           (cM == s_best_M && (cC < s_best_C || (cC == s_best_C && cE < s_best_E)));
            if (improved) {
                s_best_M = cM;
                s_best_C = cC;
                s_best_E = cE;
                for (int i = 0; i < kn; ++i) best_seqs[rep * kn + i] = seq[i];
            }
            if (!mode_polish_ce && cM <= s_target_m) {
                s_target_m = prev_s2s_dev(cM);
                s_do_reset_w = 1;
                s_bump_count = 0;
            }
        }
        __syncthreads();

        if (s_do_reset_w) {
            for (int e = tid; e < total_ev; e += bdim) {
                W_ev[e] = 8;
            }
            __syncthreads();
            reduce_exact_score_smem(K, N, s_target_m, R_re, R_im, s_red_i, s_red_ll, cM, cC, cE, cAb);
            if (tid == 0) s_cur_above = cAb;
            __syncthreads();
        } else if (s_do_bump) {
            int curM_snap = s_cur_M;
            for (int e = tid; e < total_ev; e += bdim) {
                long long sq = sq_norm((int)R_re[e], (int)R_im[e]);
                if ((int)sq >= curM_snap) {
                    int nw = (int)W_ev[e] + 12;
                    W_ev[e] = (unsigned short)((nw > 2048) ? 2048 : nw);
                } else if (sq > (long long)tm) {
                    int nw = (int)W_ev[e] + 4;
                    W_ev[e] = (unsigned short)((nw > 2048) ? 2048 : nw);
                }
            }
            if (s_do_decay) {
                for (int e = tid; e < total_ev; e += bdim) {
                    int w = (int)W_ev[e];
                    if (w > 8) {
                        W_ev[e] = (unsigned short)(8 + (((w - 8) * 3) >> 2));
                    }
                }
            }
            __syncthreads();
        }
    }

    for (int i = tid; i < kn; i += bdim) {
        cur_seqs[rep * kn + i] = seq[i];
    }
    if (tid == 0) {
        best_M[rep] = s_best_M;
        best_C[rep] = s_best_C;
        best_E[rep] = s_best_E;
        rep_target_m[rep] = s_target_m;
        rng_states[rep] = s_rng;
    }
}

// Helper: exact fixed-point integer exp(-excess / T) scaled to [0, 2^30] using 256-entry exp_lut.
__device__ __forceinline__ unsigned int exp_weight_q30(
    long long excess,
    long long beta_q24,
    const unsigned int* __restrict__ exp_lut
) {
    if (excess <= 0LL) return (1u << 30);
    if (beta_q24 <= 0LL || excess >= (1LL << 34)) return 0u;
    long long x_q12 = (excess * beta_q24) >> 12;
    long long u = x_q12 >> 8;
    if (u >= 255LL) return 0u;
    unsigned int frac = (unsigned int)(x_q12 & 255LL);
    unsigned int p0 = exp_lut[(int)u];
    unsigned int p1 = exp_lut[(int)u + 1];
    unsigned int prob32 = p0 - (unsigned int)(((unsigned long long)(p0 - p1) * (unsigned long long)frac) >> 8);
    return prob32 >> 2;
}

// Kernel 5: Single-Warp (32-thread) 4-State Gibbs / Heat-Bath Parallel Tempering Kernel.
// Evaluates ALL 3 alternative QPSK phases simultaneously in registers per SMEM pass, uses zero
// __syncthreads() (single warp __syncwarp() + __shfl_down_sync), keeps pen_lut/exp_lut in L1 cache
// (saving 5 KiB SMEM/block for up to 24 blocks/SM occupancy on sm_89!), and obeys exact detailed balance.
extern "C" __global__ void p70_gibbs_pt_kernel(
    int K, int N,
    int n_steps,
    int w_energy,
    const long long* __restrict__ in_pen_lut,    // [512] L1-cached read-only
    const unsigned int* __restrict__ in_exp_lut, // [256] L1-cached read-only
    const long long* __restrict__ rep_beta_q24,  // [n_rep] round(2^24 / T), 0 => greedy T=0
    unsigned char* __restrict__ cur_seqs,        // [n_rep * K * N]
    unsigned char* __restrict__ best_seqs,       // [n_rep * K * N]
    int* __restrict__ best_M,                    // [n_rep]
    int* __restrict__ best_C,                    // [n_rep]
    long long* __restrict__ best_E,              // [n_rep]
    long long* __restrict__ out_cur_pot,         // [n_rep]
    unsigned long long* __restrict__ rng_states  // [n_rep]
) {
    extern __shared__ unsigned char smem[];
    int rep = blockIdx.x;
    int lane = threadIdx.x; // 0..31 (single warp!)
    int kn = K * N;
    int n_auto = K * (N - 1);
    int n_pairs = (K * (K - 1)) / 2;
    int n_cross_lags = 2 * N - 1;
    int total_ev = n_auto + n_pairs * n_cross_lags;
    int total_cross = (K - 1) * N;
    int n_cells = K * N;

    // Compact SMEM (NO 5 KiB LUT duplication -> 2x-3x higher SM occupancy!)
    int* hist = (int*)smem;                                     // 512 * 4 B = 2048 B
    short* R_re = (short*)(hist + 512);                         // total_ev * 2 B
    short* R_im = R_re + total_ev;                              // total_ev * 2 B
    short* S_re = R_im + total_ev;                              // (N - 1) * 2 B
    short* S_im = S_re + (N - 1);                               // (N - 1) * 2 B
    unsigned char* seq = (unsigned char*)(S_im + (N - 1));      // K * N B

    for (int i = lane; i < 512; i += 32) hist[i] = 0;
    for (int i = lane; i < kn; i += 32) seq[i] = cur_seqs[rep * kn + i];
    __syncwarp();

    // Recompute R_re, R_im, S_re, S_im across the 32 lanes
    for (int idx = lane; idx < total_ev; idx += 32) {
        int re = 0, im = 0;
        if (idx < n_auto) {
            int a = idx / (N - 1);
            int s = (idx % (N - 1)) + 1;
            const unsigned char* row = seq + a * N;
            for (int t = 0; t < N - s; ++t) {
                int diff = ((int)row[t + s] - (int)row[t]) & 3;
                re += (int)c_re[diff];
                im += (int)c_im[diff];
            }
        } else {
            int rem = idx - n_auto;
            int p_idx = rem / n_cross_lags;
            int tau = (rem % n_cross_lags) - (N - 1);
            int a = 0, rem_p = p_idx;
            while (rem_p >= (K - 1 - a)) { rem_p -= (K - 1 - a); a++; }
            int b = a + 1 + rem_p;
            const unsigned char* ra = seq + a * N;
            const unsigned char* rb = seq + b * N;
            int t_lo = (tau < 0) ? (-tau) : 0;
            int t_hi = (tau > 0) ? (N - tau) : N;
            for (int t = t_lo; t < t_hi; ++t) {
                int diff = ((int)ra[t + tau] - (int)rb[t]) & 3;
                re += (int)c_re[diff];
                im += (int)c_im[diff];
            }
        }
        R_re[idx] = (short)re;
        R_im[idx] = (short)im;
    }
    __syncwarp();

    for (int s_idx = lane; s_idx < N - 1; s_idx += 32) {
        int sr = 0, si = 0;
        for (int a = 0; a < K; ++a) {
            int eidx = a * (N - 1) + s_idx;
            sr += (int)R_re[eidx];
            si += (int)R_im[eidx];
        }
        S_re[s_idx] = (short)sr;
        S_im[s_idx] = (short)si;
    }

    long long loc_E = 0, loc_pen = 0;
    int loc_max = 0;
    for (int idx = lane; idx < total_ev; idx += 32) {
        long long sq = sq_norm((int)R_re[idx], (int)R_im[idx]);
        int bkt = (sq >= 511LL) ? 511 : (int)sq;
        atomicAdd(&hist[bkt], 1);
        loc_E += sq;
        loc_pen += lut_penalty(sq, in_pen_lut);
        if ((int)sq > loc_max) loc_max = (int)sq;
    }
    for (int off = 16; off > 0; off >>= 1) {
        loc_E += __shfl_down_sync(0xFFFFFFFFu, loc_E, off);
        loc_pen += __shfl_down_sync(0xFFFFFFFFu, loc_pen, off);
        int om = __shfl_down_sync(0xFFFFFFFFu, loc_max, off);
        if (om > loc_max) loc_max = om;
    }
    __syncwarp();

    // Scalar state owned by lane 0 in registers!
    int cur_M = loc_max;
    int cur_C = (hist[511] == 0 && cur_M < 511) ? hist[cur_M] : 1;
    long long cur_E = loc_E;
    long long cur_pot = loc_pen + (long long)w_energy * loc_E;
    int bM = (lane == 0) ? best_M[rep] : 0;
    int bC = (lane == 0) ? best_C[rep] : 0;
    long long bE = (lane == 0) ? best_E[rep] : 0;
    unsigned long long rng_st = (lane == 0) ? rng_states[rep] : 0ULL;
    long long beta_q24 = rep_beta_q24[rep];

    int init_nb = 0;
    if (lane == 0 && hist[511] == 0 &&
        (bM <= 0 || cur_M < bM || (cur_M == bM && (cur_C < bC || (cur_C == bC && cur_E < bE))))) {
        bM = cur_M; bC = cur_C; bE = cur_E; init_nb = 1;
    }
    init_nb = __shfl_sync(0xFFFFFFFFu, init_nb, 0);
    if (init_nb) {
        for (int i = lane; i < kn; i += 32) best_seqs[rep * kn + i] = seq[i];
    }
    __syncwarp();

    for (int step = 0; step < n_steps; ++step) {
        int cell = 0;
        if (lane == 0) {
            unsigned long long r = splitmix64_next(rng_st);
            cell = (int)(r % (unsigned long long)n_cells);
        }
        cell = __shfl_sync(0xFFFFFFFFu, cell, 0);
        int k = cell / N;
        int t = cell % N;
        int old_p = (int)seq[k * N + t];
        int p1 = (old_p + 1) & 3;
        int p2 = (old_p + 2) & 3;
        int p3 = (old_p + 3) & 3;
        int or0 = (int)c_re[old_p], oi0 = (int)c_im[old_p];
        int dr1 = (int)c_re[p1] - or0, di1 = (int)c_im[p1] - oi0;
        int dr2 = (int)c_re[p2] - or0, di2 = (int)c_im[p2] - oi0;
        int dr3 = (int)c_re[p3] - or0, di3 = (int)c_im[p3] - oi0;

        const unsigned char* row_k = seq + k * N;
        int auto_base = k * (N - 1);

        long long dpen1 = 0, dpen2 = 0, dpen3 = 0;
        long long dE1 = 0, dE2 = 0, dE3 = 0;

        // 1. Auto lags s = 1..N-1: evaluate ALL 3 phases simultaneously!
        for (int s = 1 + lane; s < N; s += 32) {
            int eidx = auto_base + (s - 1);
            int ore = (int)R_re[eidx];
            int oim = (int)R_im[eidx];
            long long osq = sq_norm(ore, oim);
            long long open_v = lut_penalty(osq, in_pen_lut);
            int sre = (int)S_re[s - 1];
            int sim = (int)S_im[s - 1];
            long long ssq = sq_norm(sre, sim);

            int has_lo = (t >= s);
            int has_hi = (t + s < N);
            int lr = 0, li = 0, hr = 0, hi = 0;
            if (has_lo) { int pl = (int)row_k[t - s]; lr = (int)c_re[pl]; li = (int)c_im[pl]; }
            if (has_hi) { int ph = (int)row_k[t + s]; hr = (int)c_re[ph]; hi = (int)c_im[ph]; }

            // Phase +1
            {
                int dRr = (has_lo ? (dr1 * lr + di1 * li) : 0) + (has_hi ? (hr * dr1 + hi * di1) : 0);
                int dRi = (has_lo ? (di1 * lr - dr1 * li) : 0) + (has_hi ? (hi * dr1 - hr * di1) : 0);
                if (dRr != 0 || dRi != 0) {
                    dpen1 += lut_penalty(sq_norm(ore + dRr, oim + dRi), in_pen_lut) - open_v;
                    dE1 += sq_norm(sre + dRr, sim + dRi) - ssq;
                }
            }
            // Phase +2
            {
                int dRr = (has_lo ? (dr2 * lr + di2 * li) : 0) + (has_hi ? (hr * dr2 + hi * di2) : 0);
                int dRi = (has_lo ? (di2 * lr - dr2 * li) : 0) + (has_hi ? (hi * dr2 - hr * di2) : 0);
                if (dRr != 0 || dRi != 0) {
                    dpen2 += lut_penalty(sq_norm(ore + dRr, oim + dRi), in_pen_lut) - open_v;
                    dE2 += sq_norm(sre + dRr, sim + dRi) - ssq;
                }
            }
            // Phase +3
            {
                int dRr = (has_lo ? (dr3 * lr + di3 * li) : 0) + (has_hi ? (hr * dr3 + hi * di3) : 0);
                int dRi = (has_lo ? (di3 * lr - dr3 * li) : 0) + (has_hi ? (hi * dr3 - hr * di3) : 0);
                if (dRr != 0 || dRi != 0) {
                    dpen3 += lut_penalty(sq_norm(ore + dRr, oim + dRi), in_pen_lut) - open_v;
                    dE3 += sq_norm(sre + dRr, sim + dRi) - ssq;
                }
            }
        }

        // 2. Cross lags (K - 1) * N: read R_re/R_im ONCE, evaluate ALL 3 phases in registers!
        for (int idx = lane; idx < total_cross; idx += 32) {
            int bi_ord = idx / N;
            int u = idx % N;
            int b = (bi_ord < k) ? bi_ord : (bi_ord + 1);
            int pb = (int)seq[b * N + u];
            int br = (int)c_re[pb];
            int bi = (int)c_im[pb];
            int eidx;
            int d1r, d1i, d2r, d2i, d3r, d3i;
            if (k < b) {
                int p_idx = pair_index(K, k, b);
                eidx = n_auto + p_idx * n_cross_lags + (N - 1) + (t - u);
                d1r = dr1 * br + di1 * bi; d1i = di1 * br - dr1 * bi;
                d2r = dr2 * br + di2 * bi; d2i = di2 * br - dr2 * bi;
                d3r = dr3 * br + di3 * bi; d3i = di3 * br - dr3 * bi;
            } else {
                int p_idx = pair_index(K, b, k);
                eidx = n_auto + p_idx * n_cross_lags + (N - 1) + (u - t);
                d1r = br * dr1 + bi * di1; d1i = bi * dr1 - br * di1;
                d2r = br * dr2 + bi * di2; d2i = bi * dr2 - br * di2;
                d3r = br * dr3 + bi * di3; d3i = bi * dr3 - br * di3;
            }
            int ore = (int)R_re[eidx];
            int oim = (int)R_im[eidx];
            long long open_v = lut_penalty(sq_norm(ore, oim), in_pen_lut);
            dpen1 += lut_penalty(sq_norm(ore + d1r, oim + d1i), in_pen_lut) - open_v;
            dpen2 += lut_penalty(sq_norm(ore + d2r, oim + d2i), in_pen_lut) - open_v;
            dpen3 += lut_penalty(sq_norm(ore + d3r, oim + d3i), in_pen_lut) - open_v;
        }

        // Pure register warp reduction (ZERO SMEM traffic, ZERO __syncthreads()!)
        for (int off = 16; off > 0; off >>= 1) {
            dpen1 += __shfl_down_sync(0xFFFFFFFFu, dpen1, off);
            dpen2 += __shfl_down_sync(0xFFFFFFFFu, dpen2, off);
            dpen3 += __shfl_down_sync(0xFFFFFFFFu, dpen3, off);
            dE1 += __shfl_down_sync(0xFFFFFFFFu, dE1, off);
            dE2 += __shfl_down_sync(0xFFFFFFFFu, dE2, off);
            dE3 += __shfl_down_sync(0xFFFFFFFFu, dE3, off);
        }

        int chosen_m = 0;
        if (lane == 0) {
            long long dp[4];
            long long dEs[4];
            dp[0] = 0LL; dEs[0] = 0LL;
            dp[1] = dpen1 + (long long)w_energy * dE1; dEs[1] = dE1;
            dp[2] = dpen2 + (long long)w_energy * dE2; dEs[2] = dE2;
            dp[3] = dpen3 + (long long)w_energy * dE3; dEs[3] = dE3;

            long long min_dp = dp[0];
            if (dp[1] < min_dp) min_dp = dp[1];
            if (dp[2] < min_dp) min_dp = dp[2];
            if (dp[3] < min_dp) min_dp = dp[3];

            if (beta_q24 <= 0LL) {
                // T = 0 greedy with neutral plateau surfing (prefer moving among tied minima!)
                int cands[4];
                int n_c = 0;
                for (int m = 1; m < 4; ++m) {
                    if (dp[m] == min_dp) cands[n_c++] = m;
                }
                if (n_c == 0) {
                    chosen_m = 0;
                } else {
                    unsigned long long r = splitmix64_next(rng_st);
                    chosen_m = cands[(int)(r % (unsigned long long)n_c)];
                }
            } else {
                // Exact 4-state Gibbs / Heat-Bath Boltzmann sampling (ZERO floats!)
                unsigned long long w0 = (unsigned long long)exp_weight_q30(dp[0] - min_dp, beta_q24, in_exp_lut);
                unsigned long long w1 = (unsigned long long)exp_weight_q30(dp[1] - min_dp, beta_q24, in_exp_lut);
                unsigned long long w2 = (unsigned long long)exp_weight_q30(dp[2] - min_dp, beta_q24, in_exp_lut);
                unsigned long long w3 = (unsigned long long)exp_weight_q30(dp[3] - min_dp, beta_q24, in_exp_lut);
                unsigned long long wtot = w0 + w1 + w2 + w3;
                unsigned long long r = splitmix64_next(rng_st) % wtot;
                if (r < w0) chosen_m = 0;
                else if (r < w0 + w1) chosen_m = 1;
                else if (r < w0 + w1 + w2) chosen_m = 2;
                else chosen_m = 3;
            }
            if (chosen_m > 0) {
                cur_E += dEs[chosen_m];
                cur_pot += dp[chosen_m];
            }
        }
        chosen_m = __shfl_sync(0xFFFFFFFFu, chosen_m, 0);

        if (chosen_m > 0) {
            int new_p = (old_p + chosen_m) & 3;
            int dr = (int)c_re[new_p] - or0;
            int di = (int)c_im[new_p] - oi0;
            int my_max_nsq = 0;

            for (int s = 1 + lane; s < N; s += 32) {
                int dRr = 0, dRi = 0;
                if (t >= s) {
                    int pl = (int)row_k[t - s];
                    int xr = (int)c_re[pl], xi = (int)c_im[pl];
                    dRr += dr * xr + di * xi;
                    dRi += di * xr - dr * xi;
                }
                if (t + s < N) {
                    int ph = (int)row_k[t + s];
                    int xr = (int)c_re[ph], xi = (int)c_im[ph];
                    dRr += xr * dr + xi * di;
                    dRi += xi * dr - xr * di;
                }
                if (dRr != 0 || dRi != 0) {
                    int eidx = auto_base + (s - 1);
                    int ore = (int)R_re[eidx], oim = (int)R_im[eidx];
                    int nre = ore + dRr, nim = oim + dRi;
                    long long osq = sq_norm(ore, oim);
                    long long nsq = sq_norm(nre, nim);
                    R_re[eidx] = (short)nre;
                    R_im[eidx] = (short)nim;
                    S_re[s - 1] = (short)((int)S_re[s - 1] + dRr);
                    S_im[s - 1] = (short)((int)S_im[s - 1] + dRi);
                    int ob = (osq >= 511LL) ? 511 : (int)osq;
                    int nb = (nsq >= 511LL) ? 511 : (int)nsq;
                    if (ob != nb) {
                        atomicAdd(&hist[ob], -1);
                        atomicAdd(&hist[nb], 1);
                    }
                    if ((int)nsq > my_max_nsq) my_max_nsq = (int)nsq;
                }
            }

            for (int idx = lane; idx < total_cross; idx += 32) {
                int bi_ord = idx / N;
                int u = idx % N;
                int b = (bi_ord < k) ? bi_ord : (bi_ord + 1);
                int pb = (int)seq[b * N + u];
                int br = (int)c_re[pb], bi = (int)c_im[pb];
                int eidx, dRr, dRi;
                if (k < b) {
                    int p_idx = pair_index(K, k, b);
                    eidx = n_auto + p_idx * n_cross_lags + (N - 1) + (t - u);
                    dRr = dr * br + di * bi; dRi = di * br - dr * bi;
                } else {
                    int p_idx = pair_index(K, b, k);
                    eidx = n_auto + p_idx * n_cross_lags + (N - 1) + (u - t);
                    dRr = br * dr + bi * di; dRi = bi * dr - br * di;
                }
                int ore = (int)R_re[eidx], oim = (int)R_im[eidx];
                int nre = ore + dRr, nim = oim + dRi;
                long long osq = sq_norm(ore, oim);
                long long nsq = sq_norm(nre, nim);
                R_re[eidx] = (short)nre;
                R_im[eidx] = (short)nim;
                int ob = (osq >= 511LL) ? 511 : (int)osq;
                int nb = (nsq >= 511LL) ? 511 : (int)nsq;
                if (ob != nb) {
                    atomicAdd(&hist[ob], -1);
                    atomicAdd(&hist[nb], 1);
                }
                if ((int)nsq > my_max_nsq) my_max_nsq = (int)nsq;
            }

            for (int off = 16; off > 0; off >>= 1) {
                int om = __shfl_down_sync(0xFFFFFFFFu, my_max_nsq, off);
                if (om > my_max_nsq) my_max_nsq = om;
            }
            __syncwarp();

            int new_best = 0;
            if (lane == 0) {
                seq[k * N + t] = (unsigned char)new_p;
                if (hist[511] == 0) {
                    int cm = cur_M;
                    if (my_max_nsq > cm) cm = my_max_nsq;
                    if (cm >= 511) cm = 510;
                    while (cm > 0 && hist[cm] == 0) cm--;
                    int cc = hist[cm];
                    cur_M = cm;
                    cur_C = cc;
                    if (bM <= 0 || cm < bM || (cm == bM && (cc < bC || (cc == bC && cur_E < bE)))) {
                        bM = cm; bC = cc; bE = cur_E;
                        new_best = 1;
                    }
                } else {
                    cur_M = 511;
                }
            }
            new_best = __shfl_sync(0xFFFFFFFFu, new_best, 0);
            if (new_best) {
                for (int i = lane; i < kn; i += 32) best_seqs[rep * kn + i] = seq[i];
            }
            __syncwarp();
        }
    }

    for (int i = lane; i < kn; i += 32) cur_seqs[rep * kn + i] = seq[i];
    if (lane == 0) {
        best_M[rep] = bM;
        best_C[rep] = bC;
        best_E[rep] = bE;
        out_cur_pot[rep] = cur_pot;
        rng_states[rep] = rng_st;
    }
}

__device__ __forceinline__ void warp_reduce_max_cnt(int& mx, int& mc) {
    for (int off = 16; off > 0; off >>= 1) {
        int om = __shfl_down_sync(0xFFFFFFFFu, mx, off);
        int oc = __shfl_down_sync(0xFFFFFFFFu, mc, off);
        if (om > mx) {
            mx = om;
            mc = oc;
        } else if (om == mx) {
            mc += oc;
        }
    }
}

extern "C" __global__ void p70_lex_gibbs_pt_kernel(
    int K,
    int N,
    int n_steps,
    int w_M,
    int w_C,
    int w_energy,
    const long long* __restrict__ in_pen_lut,    // [512] L1-cached read-only
    const unsigned int* __restrict__ in_exp_lut, // [256] L1-cached read-only
    const long long* __restrict__ rep_beta_q24,  // [n_rep] round(2^24 / T), 0 => greedy T=0
    unsigned char* __restrict__ cur_seqs,        // [n_rep * K * N]
    unsigned char* __restrict__ best_seqs,       // [n_rep * K * N]
    int* __restrict__ best_M,                    // [n_rep]
    int* __restrict__ best_C,                    // [n_rep]
    long long* __restrict__ best_E,              // [n_rep]
    long long* __restrict__ out_cur_pot,         // [n_rep]
    unsigned long long* __restrict__ rng_states  // [n_rep]
) {
    extern __shared__ unsigned char smem[];
    int rep = blockIdx.x;
    int lane = threadIdx.x; // 0..31 (single warp!)
    int kn = K * N;
    int n_auto = K * (N - 1);
    int n_pairs = (K * (K - 1)) / 2;
    int n_cross_lags = 2 * N - 1;
    int total_ev = n_auto + n_pairs * n_cross_lags;
    int total_cross = (K - 1) * N;
    int n_cells = K * N;

    int* hist = (int*)smem;                                     // 512 * 4 B = 2048 B
    short* R_re = (short*)(hist + 512);                         // total_ev * 2 B
    short* R_im = R_re + total_ev;                              // total_ev * 2 B
    short* S_re = R_im + total_ev;                              // (N - 1) * 2 B
    short* S_im = S_re + (N - 1);                               // (N - 1) * 2 B
    unsigned char* seq = (unsigned char*)(S_im + (N - 1));      // K * N B

    for (int i = lane; i < 512; i += 32) hist[i] = 0;
    for (int i = lane; i < kn; i += 32) seq[i] = cur_seqs[rep * kn + i];
    __syncwarp();

    for (int idx = lane; idx < total_ev; idx += 32) {
        int re = 0, im = 0;
        if (idx < n_auto) {
            int a = idx / (N - 1);
            int s = (idx % (N - 1)) + 1;
            const unsigned char* row = seq + a * N;
            for (int t = 0; t < N - s; ++t) {
                int diff = ((int)row[t + s] - (int)row[t]) & 3;
                re += (int)c_re[diff];
                im += (int)c_im[diff];
            }
        } else {
            int rem = idx - n_auto;
            int p_idx = rem / n_cross_lags;
            int tau = (rem % n_cross_lags) - (N - 1);
            int a = 0, rem_p = p_idx;
            while (rem_p >= (K - 1 - a)) { rem_p -= (K - 1 - a); a++; }
            int b = a + 1 + rem_p;
            const unsigned char* ra = seq + a * N;
            const unsigned char* rb = seq + b * N;
            int t_lo = (tau < 0) ? (-tau) : 0;
            int t_hi = (tau > 0) ? (N - tau) : N;
            for (int t = t_lo; t < t_hi; ++t) {
                int diff = ((int)ra[t + tau] - (int)rb[t]) & 3;
                re += (int)c_re[diff];
                im += (int)c_im[diff];
            }
        }
        R_re[idx] = (short)re;
        R_im[idx] = (short)im;
    }
    __syncwarp();

    for (int s_idx = lane; s_idx < N - 1; s_idx += 32) {
        int sr = 0, si = 0;
        for (int a = 0; a < K; ++a) {
            int eidx = a * (N - 1) + s_idx;
            sr += (int)R_re[eidx];
            si += (int)R_im[eidx];
        }
        S_re[s_idx] = (short)sr;
        S_im[s_idx] = (short)si;
    }

    long long loc_E = 0, loc_pen = 0;
    int loc_max = 0;
    for (int idx = lane; idx < total_ev; idx += 32) {
        long long sq = sq_norm((int)R_re[idx], (int)R_im[idx]);
        int bkt = (sq >= 511LL) ? 511 : (int)sq;
        atomicAdd(&hist[bkt], 1);
        loc_E += sq;
        loc_pen += lut_penalty(sq, in_pen_lut);
        if ((int)sq > loc_max) loc_max = (int)sq;
    }
    for (int off = 16; off > 0; off >>= 1) {
        loc_E += __shfl_down_sync(0xFFFFFFFFu, loc_E, off);
        loc_pen += __shfl_down_sync(0xFFFFFFFFu, loc_pen, off);
        int om = __shfl_down_sync(0xFFFFFFFFu, loc_max, off);
        if (om > loc_max) loc_max = om;
    }
    __syncwarp();

    int cur_M = loc_max;
    int cur_C = (hist[511] == 0 && cur_M < 511) ? hist[cur_M] : 1;
    int prev_M = 0;
    int prev_C = 0;
    if (lane == 0 && hist[511] == 0 && cur_M < 511) {
        int pm = cur_M - 1;
        while (pm > 0 && hist[pm] == 0) pm--;
        prev_M = pm;
        prev_C = hist[pm];
    }
    long long cur_E = loc_E;
    long long cur_pen = loc_pen;
    long long cur_pot = (long long)w_M * (long long)cur_M + (long long)w_C * (long long)cur_C
                        + cur_pen + (long long)w_energy * cur_E;
    int bM = (lane == 0) ? best_M[rep] : 0;
    int bC = (lane == 0) ? best_C[rep] : 0;
    long long bE = (lane == 0) ? best_E[rep] : 0;
    unsigned long long rng_st = (lane == 0) ? rng_states[rep] : 0ULL;
    long long beta_q24 = rep_beta_q24[rep];

    int init_nb = 0;
    if (lane == 0 && hist[511] == 0 &&
        (bM <= 0 || cur_M < bM || (cur_M == bM && (cur_C < bC || (cur_C == bC && cur_E < bE))))) {
        bM = cur_M; bC = cur_C; bE = cur_E; init_nb = 1;
    }
    init_nb = __shfl_sync(0xFFFFFFFFu, init_nb, 0);
    if (init_nb) {
        for (int i = lane; i < kn; i += 32) best_seqs[rep * kn + i] = seq[i];
    }
    __syncwarp();

    for (int step = 0; step < n_steps; ++step) {
        int cell = 0;
        if (lane == 0) {
            unsigned long long r = splitmix64_next(rng_st);
            cell = (int)(r % (unsigned long long)n_cells);
        }
        cell = __shfl_sync(0xFFFFFFFFu, cell, 0);
        int cM = __shfl_sync(0xFFFFFFFFu, cur_M, 0);
        int pM = __shfl_sync(0xFFFFFFFFu, prev_M, 0);

        int k = cell / N;
        int t = cell % N;
        int old_p = (int)seq[k * N + t];
        int p1 = (old_p + 1) & 3;
        int p2 = (old_p + 2) & 3;
        int p3 = (old_p + 3) & 3;
        int or0 = (int)c_re[old_p], oi0 = (int)c_im[old_p];
        int dr1 = (int)c_re[p1] - or0, di1 = (int)c_im[p1] - oi0;
        int dr2 = (int)c_re[p2] - or0, di2 = (int)c_im[p2] - oi0;
        int dr3 = (int)c_re[p3] - or0, di3 = (int)c_im[p3] - oi0;

        const unsigned char* row_k = seq + k * N;
        int auto_base = k * (N - 1);

        long long dpen1 = 0, dpen2 = 0, dpen3 = 0;
        long long dE1 = 0, dE2 = 0, dE3 = 0;
        int mx1 = -1, mc1 = 0, dm1 = 0, dp1 = 0;
        int mx2 = -1, mc2 = 0, dm2 = 0, dp2 = 0;
        int mx3 = -1, mc3 = 0, dm3 = 0, dp3 = 0;

        // 1. Auto lags s = 1..N-1: exact (max_nsq, cnt, d_cM, d_pM, dpen, dE) for all 3 phases!
        for (int s = 1 + lane; s < N; s += 32) {
            int eidx = auto_base + (s - 1);
            int ore = (int)R_re[eidx];
            int oim = (int)R_im[eidx];
            int osq = (int)sq_norm(ore, oim);
            long long open_v = lut_penalty((long long)osq, in_pen_lut);
            int sre = (int)S_re[s - 1];
            int sim = (int)S_im[s - 1];
            long long ssq = sq_norm(sre, sim);
            int o_is_cM = (osq == cM) ? 1 : 0;
            int o_is_pM = (osq == pM) ? 1 : 0;

            int has_lo = (t >= s);
            int has_hi = (t + s < N);
            int lr = 0, li = 0, hr = 0, hi = 0;
            if (has_lo) { int pl = (int)row_k[t - s]; lr = (int)c_re[pl]; li = (int)c_im[pl]; }
            if (has_hi) { int ph = (int)row_k[t + s]; hr = (int)c_re[ph]; hi = (int)c_im[ph]; }

            // Phase +1
            {
                int dRr = (has_lo ? (dr1 * lr + di1 * li) : 0) + (has_hi ? (hr * dr1 + hi * di1) : 0);
                int dRi = (has_lo ? (di1 * lr - dr1 * li) : 0) + (has_hi ? (hi * dr1 - hr * di1) : 0);
                if (dRr != 0 || dRi != 0) {
                    int nsq = (int)sq_norm(ore + dRr, oim + dRi);
                    dpen1 += lut_penalty((long long)nsq, in_pen_lut) - open_v;
                    dE1 += sq_norm(sre + dRr, sim + dRi) - ssq;
                    if (nsq > mx1) { mx1 = nsq; mc1 = 1; }
                    else if (nsq == mx1) { mc1 += 1; }
                    dm1 += ((nsq == cM) ? 1 : 0) - o_is_cM;
                    dp1 += ((nsq == pM) ? 1 : 0) - o_is_pM;
                }
            }
            // Phase +2
            {
                int dRr = (has_lo ? (dr2 * lr + di2 * li) : 0) + (has_hi ? (hr * dr2 + hi * di2) : 0);
                int dRi = (has_lo ? (di2 * lr - dr2 * li) : 0) + (has_hi ? (hi * dr2 - hr * di2) : 0);
                if (dRr != 0 || dRi != 0) {
                    int nsq = (int)sq_norm(ore + dRr, oim + dRi);
                    dpen2 += lut_penalty((long long)nsq, in_pen_lut) - open_v;
                    dE2 += sq_norm(sre + dRr, sim + dRi) - ssq;
                    if (nsq > mx2) { mx2 = nsq; mc2 = 1; }
                    else if (nsq == mx2) { mc2 += 1; }
                    dm2 += ((nsq == cM) ? 1 : 0) - o_is_cM;
                    dp2 += ((nsq == pM) ? 1 : 0) - o_is_pM;
                }
            }
            // Phase +3
            {
                int dRr = (has_lo ? (dr3 * lr + di3 * li) : 0) + (has_hi ? (hr * dr3 + hi * di3) : 0);
                int dRi = (has_lo ? (di3 * lr - dr3 * li) : 0) + (has_hi ? (hi * dr3 - hr * di3) : 0);
                if (dRr != 0 || dRi != 0) {
                    int nsq = (int)sq_norm(ore + dRr, oim + dRi);
                    dpen3 += lut_penalty((long long)nsq, in_pen_lut) - open_v;
                    dE3 += sq_norm(sre + dRr, sim + dRi) - ssq;
                    if (nsq > mx3) { mx3 = nsq; mc3 = 1; }
                    else if (nsq == mx3) { mc3 += 1; }
                    dm3 += ((nsq == cM) ? 1 : 0) - o_is_cM;
                    dp3 += ((nsq == pM) ? 1 : 0) - o_is_pM;
                }
            }
        }

        // 2. Cross lags (K - 1) * N
        for (int idx = lane; idx < total_cross; idx += 32) {
            int bi_ord = idx / N;
            int u = idx % N;
            int b = (bi_ord < k) ? bi_ord : (bi_ord + 1);
            int pb = (int)seq[b * N + u];
            int br = (int)c_re[pb];
            int bi = (int)c_im[pb];
            int eidx;
            int d1r, d1i, d2r, d2i, d3r, d3i;
            if (k < b) {
                int p_idx = pair_index(K, k, b);
                eidx = n_auto + p_idx * n_cross_lags + (N - 1) + (t - u);
                d1r = dr1 * br + di1 * bi; d1i = di1 * br - dr1 * bi;
                d2r = dr2 * br + di2 * bi; d2i = di2 * br - dr2 * bi;
                d3r = dr3 * br + di3 * bi; d3i = di3 * br - dr3 * bi;
            } else {
                int p_idx = pair_index(K, b, k);
                eidx = n_auto + p_idx * n_cross_lags + (N - 1) + (u - t);
                d1r = br * dr1 + bi * di1; d1i = bi * dr1 - br * di1;
                d2r = br * dr2 + bi * di2; d2i = bi * dr2 - br * di2;
                d3r = br * dr3 + bi * di3; d3i = bi * dr3 - br * di3;
            }
            int ore = (int)R_re[eidx];
            int oim = (int)R_im[eidx];
            int osq = (int)sq_norm(ore, oim);
            long long open_v = lut_penalty((long long)osq, in_pen_lut);
            int o_is_cM = (osq == cM) ? 1 : 0;
            int o_is_pM = (osq == pM) ? 1 : 0;

            int n1 = (int)sq_norm(ore + d1r, oim + d1i);
            dpen1 += lut_penalty((long long)n1, in_pen_lut) - open_v;
            if (n1 > mx1) { mx1 = n1; mc1 = 1; } else if (n1 == mx1) { mc1 += 1; }
            dm1 += ((n1 == cM) ? 1 : 0) - o_is_cM;
            dp1 += ((n1 == pM) ? 1 : 0) - o_is_pM;

            int n2 = (int)sq_norm(ore + d2r, oim + d2i);
            dpen2 += lut_penalty((long long)n2, in_pen_lut) - open_v;
            if (n2 > mx2) { mx2 = n2; mc2 = 1; } else if (n2 == mx2) { mc2 += 1; }
            dm2 += ((n2 == cM) ? 1 : 0) - o_is_cM;
            dp2 += ((n2 == pM) ? 1 : 0) - o_is_pM;

            int n3 = (int)sq_norm(ore + d3r, oim + d3i);
            dpen3 += lut_penalty((long long)n3, in_pen_lut) - open_v;
            if (n3 > mx3) { mx3 = n3; mc3 = 1; } else if (n3 == mx3) { mc3 += 1; }
            dm3 += ((n3 == cM) ? 1 : 0) - o_is_cM;
            dp3 += ((n3 == pM) ? 1 : 0) - o_is_pM;
        }

        // Pure register warp reductions (ZERO SMEM traffic, ZERO __syncthreads()!)
        warp_reduce_max_cnt(mx1, mc1);
        warp_reduce_max_cnt(mx2, mc2);
        warp_reduce_max_cnt(mx3, mc3);
        for (int off = 16; off > 0; off >>= 1) {
            dm1 += __shfl_down_sync(0xFFFFFFFFu, dm1, off);
            dp1 += __shfl_down_sync(0xFFFFFFFFu, dp1, off);
            dm2 += __shfl_down_sync(0xFFFFFFFFu, dm2, off);
            dp2 += __shfl_down_sync(0xFFFFFFFFu, dp2, off);
            dm3 += __shfl_down_sync(0xFFFFFFFFu, dm3, off);
            dp3 += __shfl_down_sync(0xFFFFFFFFu, dp3, off);
            dpen1 += __shfl_down_sync(0xFFFFFFFFu, dpen1, off);
            dpen2 += __shfl_down_sync(0xFFFFFFFFu, dpen2, off);
            dpen3 += __shfl_down_sync(0xFFFFFFFFu, dpen3, off);
            dE1 += __shfl_down_sync(0xFFFFFFFFu, dE1, off);
            dE2 += __shfl_down_sync(0xFFFFFFFFu, dE2, off);
            dE3 += __shfl_down_sync(0xFFFFFFFFu, dE3, off);
        }

        int chosen_m = 0;
        if (lane == 0) {
            long long dEs[4];
            long long dpens[4];
            long long dV[4];
            dEs[0] = 0LL; dpens[0] = 0LL; dV[0] = 0LL;
            dEs[1] = dE1; dpens[1] = dpen1;
            dEs[2] = dE2; dpens[2] = dpen2;
            dEs[3] = dE3; dpens[3] = dpen3;

            int mxs[4] = {cur_M, mx1, mx2, mx3};
            int mcs[4] = {cur_C, mc1, mc2, mc3};
            int dms[4] = {0, dm1, dm2, dm3};
            int dps[4] = {0, dp1, dp2, dp3};

            for (int m = 1; m < 4; ++m) {
                int nM = cur_M;
                int nC = cur_C;
                if (hist[511] == 0 && cur_M < 511) {
                    if (mxs[m] > cur_M) {
                        nM = mxs[m];
                        nC = mcs[m];
                    } else if (cur_C + dms[m] > 0) {
                        nM = cur_M;
                        nC = cur_C + dms[m];
                    } else {
                        if (mxs[m] > prev_M) {
                            nM = mxs[m];
                            nC = mcs[m];
                        } else if (prev_C + dps[m] > 0) {
                            nM = prev_M;
                            nC = prev_C + dps[m];
                        } else {
                            nM = (mxs[m] > 0) ? mxs[m] : ((prev_M > 1) ? (prev_M - 1) : 0);
                            nC = (mxs[m] > 0) ? mcs[m] : 1;
                        }
                    }
                }
                dV[m] = (long long)w_M * (long long)(nM - cur_M)
                        + (long long)w_C * (long long)(nC - cur_C)
                        + dpens[m]
                        + (long long)w_energy * dEs[m];
            }

            long long min_dV = dV[0];
            if (dV[1] < min_dV) min_dV = dV[1];
            if (dV[2] < min_dV) min_dV = dV[2];
            if (dV[3] < min_dV) min_dV = dV[3];

            if (beta_q24 <= 0LL) {
                int cands[4];
                int n_c = 0;
                for (int m = 1; m < 4; ++m) {
                    if (dV[m] == min_dV) cands[n_c++] = m;
                }
                if (n_c == 0) {
                    chosen_m = 0;
                } else {
                    unsigned long long r = splitmix64_next(rng_st);
                    chosen_m = cands[(int)(r % (unsigned long long)n_c)];
                }
            } else {
                unsigned long long w0 = (unsigned long long)exp_weight_q30(dV[0] - min_dV, beta_q24, in_exp_lut);
                unsigned long long w1 = (unsigned long long)exp_weight_q30(dV[1] - min_dV, beta_q24, in_exp_lut);
                unsigned long long w2 = (unsigned long long)exp_weight_q30(dV[2] - min_dV, beta_q24, in_exp_lut);
                unsigned long long w3 = (unsigned long long)exp_weight_q30(dV[3] - min_dV, beta_q24, in_exp_lut);
                unsigned long long wtot = w0 + w1 + w2 + w3;
                unsigned long long r = splitmix64_next(rng_st) % wtot;
                if (r < w0) chosen_m = 0;
                else if (r < w0 + w1) chosen_m = 1;
                else if (r < w0 + w1 + w2) chosen_m = 2;
                else chosen_m = 3;
            }
            if (chosen_m > 0) {
                cur_E += dEs[chosen_m];
                cur_pen += dpens[chosen_m];
            }
        }
        chosen_m = __shfl_sync(0xFFFFFFFFu, chosen_m, 0);

        if (chosen_m > 0) {
            int new_p = (old_p + chosen_m) & 3;
            int dr = (int)c_re[new_p] - or0;
            int di = (int)c_im[new_p] - oi0;
            int my_max_nsq = 0;

            for (int s = 1 + lane; s < N; s += 32) {
                int dRr = 0, dRi = 0;
                if (t >= s) {
                    int pl = (int)row_k[t - s];
                    int xr = (int)c_re[pl], xi = (int)c_im[pl];
                    dRr += dr * xr + di * xi;
                    dRi += di * xr - dr * xi;
                }
                if (t + s < N) {
                    int ph = (int)row_k[t + s];
                    int xr = (int)c_re[ph], xi = (int)c_im[ph];
                    dRr += xr * dr + xi * di;
                    dRi += xi * dr - xr * di;
                }
                if (dRr != 0 || dRi != 0) {
                    int eidx = auto_base + (s - 1);
                    int ore = (int)R_re[eidx], oim = (int)R_im[eidx];
                    int nre = ore + dRr, nim = oim + dRi;
                    long long osq = sq_norm(ore, oim);
                    long long nsq = sq_norm(nre, nim);
                    R_re[eidx] = (short)nre;
                    R_im[eidx] = (short)nim;
                    S_re[s - 1] = (short)((int)S_re[s - 1] + dRr);
                    S_im[s - 1] = (short)((int)S_im[s - 1] + dRi);
                    int ob = (osq >= 511LL) ? 511 : (int)osq;
                    int nb = (nsq >= 511LL) ? 511 : (int)nsq;
                    if (ob != nb) {
                        atomicAdd(&hist[ob], -1);
                        atomicAdd(&hist[nb], 1);
                    }
                    if ((int)nsq > my_max_nsq) my_max_nsq = (int)nsq;
                }
            }

            for (int idx = lane; idx < total_cross; idx += 32) {
                int bi_ord = idx / N;
                int u = idx % N;
                int b = (bi_ord < k) ? bi_ord : (bi_ord + 1);
                int pb = (int)seq[b * N + u];
                int br = (int)c_re[pb], bi = (int)c_im[pb];
                int eidx, dRr, dRi;
                if (k < b) {
                    int p_idx = pair_index(K, k, b);
                    eidx = n_auto + p_idx * n_cross_lags + (N - 1) + (t - u);
                    dRr = dr * br + di * bi; dRi = di * br - dr * bi;
                } else {
                    int p_idx = pair_index(K, b, k);
                    eidx = n_auto + p_idx * n_cross_lags + (N - 1) + (u - t);
                    dRr = br * dr + bi * di; dRi = bi * dr - br * di;
                }
                int ore = (int)R_re[eidx], oim = (int)R_im[eidx];
                int nre = ore + dRr, nim = oim + dRi;
                long long osq = sq_norm(ore, oim);
                long long nsq = sq_norm(nre, nim);
                R_re[eidx] = (short)nre;
                R_im[eidx] = (short)nim;
                int ob = (osq >= 511LL) ? 511 : (int)osq;
                int nb = (nsq >= 511LL) ? 511 : (int)nsq;
                if (ob != nb) {
                    atomicAdd(&hist[ob], -1);
                    atomicAdd(&hist[nb], 1);
                }
                if ((int)nsq > my_max_nsq) my_max_nsq = (int)nsq;
            }

            for (int off = 16; off > 0; off >>= 1) {
                int om = __shfl_down_sync(0xFFFFFFFFu, my_max_nsq, off);
                if (om > my_max_nsq) my_max_nsq = om;
            }
            __syncwarp();

            int new_best = 0;
            if (lane == 0) {
                seq[k * N + t] = (unsigned char)new_p;
                if (hist[511] == 0) {
                    int cm = cur_M;
                    if (my_max_nsq > cm) cm = my_max_nsq;
                    if (cm >= 511) cm = 510;
                    while (cm > 0 && hist[cm] == 0) cm--;
                    int cc = hist[cm];
                    cur_M = cm;
                    cur_C = cc;
                    int pm = cm - 1;
                    while (pm > 0 && hist[pm] == 0) pm--;
                    prev_M = pm;
                    prev_C = hist[pm];
                    if (bM <= 0 || cm < bM || (cm == bM && (cc < bC || (cc == bC && cur_E < bE)))) {
                        bM = cm; bC = cc; bE = cur_E;
                        new_best = 1;
                    }
                } else {
                    cur_M = 511;
                    cur_C = hist[511];
                    prev_M = 510;
                    prev_C = hist[510];
                }
                cur_pot = (long long)w_M * (long long)cur_M + (long long)w_C * (long long)cur_C
                          + cur_pen + (long long)w_energy * cur_E;
            }
            new_best = __shfl_sync(0xFFFFFFFFu, new_best, 0);
            if (new_best) {
                for (int i = lane; i < kn; i += 32) best_seqs[rep * kn + i] = seq[i];
            }
            __syncwarp();
        }
    }

    for (int i = lane; i < kn; i += 32) cur_seqs[rep * kn + i] = seq[i];
    if (lane == 0) {
        best_M[rep] = bM;
        best_C[rep] = bC;
        best_E[rep] = bE;
        out_cur_pot[rep] = cur_pot;
        rng_states[rep] = rng_st;
    }
}
