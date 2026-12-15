"""Zero-toolkit NVRTC 13.0 + nvcuda.dll ctypes driver for cuda/p70_smem_sm89.cu (sm_89).

Honors all Mechanical Walls:
  - Zero #include directives in cuda/p70_smem_sm89.cu
  - Zero floating-point correlation accumulation (100% exact int16/int32/int64 SMEM arithmetic)
  - Compiles strictly with --gpu-architecture=sm_89 via Ollama NVRTC 13.0 (SetDllDirectoryA +
    preloaded nvrtc-builtins64_130.dll)
  - Passes ctypes.addressof(arg) to cuLaunchKernel (never ctypes.byref)
  - Supports Parallel Tempering replica exchange, anytime --stop-file / --wall-budget-sec
    checkpointing (rc=3), and clean cuCtxDestroy_v2 teardown (size_vram == 0)
"""

from __future__ import annotations

import ctypes
import os
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Sequence

import numpy as np

from p70_codebook.verifier import (
    canonicalize_codebook,
    normalize_row0,
    parse_sequences,
    s2s_ladder_below,
    score_codebook_bigint,
)

CUdevice = ctypes.c_int
CUcontext = ctypes.c_void_p
CUmodule = ctypes.c_void_p
CUfunction = ctypes.c_void_p
CUstream = ctypes.c_void_p
CUdeviceptr = ctypes.c_uint64
nvrtcProgram = ctypes.c_void_p

CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES = 8
BLOCK_THREADS = 128
SA_BLOCK_THREADS = 64
GIBBS_BLOCK_THREADS = 32
DEFAULT_SMEM_LIMIT = 45056  # 44 KiB
OPTIN_SMEM_LIMIT = 98304  # 96 KiB


def default_cu_path() -> Path:
    return Path(__file__).resolve().parents[2] / "cuda" / "p70_smem_sm89.cu"


def audit_cuda_source_static(cu_path: Path | None = None) -> dict[str, Any]:
    """Static Mechanical Wall audit (0 B GPU): zero #include directives and zero float correlation ops."""
    path = cu_path or default_cu_path()
    text = path.read_text(encoding="utf-8")
    # Strip line and block comments before scanning
    clean = re.sub(r"/\*.*?\*/", "", text, flags=re.DOTALL)
    clean = re.sub(r"//[^\n]*", "", clean)

    includes = re.findall(r"^\s*#\s*include\b.*$", clean, flags=re.MULTILINE)
    float_tokens = re.findall(r"\b(?:float|double|__half|__nv_bfloat16|fmaf|fmad|__fadd|__fmul)\b", clean)
    return {
        "cu_path": str(path),
        "include_count": len(includes),
        "float_token_count": len(float_tokens),
        "zero_include_ok": len(includes) == 0,
        "zero_float_ok": len(float_tokens) == 0,
    }


def compute_verify_smem_bytes(k: int, n: int, bdim: int = BLOCK_THREADS) -> int:
    """Exact dynamic SMEM byte count for p70_verify_delta_kernel."""
    total_ev = k * (n - 1) + (k * (k - 1) // 2) * (2 * n - 1)
    size = bdim * 8 + 3 * bdim * 4 + 2 * total_ev * 2 + 2 * (n - 1) * 2 + k * n
    return ((size + 15) // 16) * 16


def compute_tabu_smem_bytes(k: int, n: int, bdim: int = BLOCK_THREADS) -> int:
    """Exact dynamic SMEM byte count for p70_tabu_pt_kernel."""
    kn = k * n
    total_ev = k * (n - 1) + (k * (k - 1) // 2) * (2 * n - 1)
    size = (
        2 * bdim * 8  # s_red_ll + s_mv_score
        + 5 * bdim * 4  # s_red_i (3*bdim) + s_mv_idx + s_mv_dabove
        + kn * 4  # tabu_until
        + 2 * total_ev * 2  # R_re + R_im (int16)
        + 2 * (n - 1) * 2  # S_re + S_im (int16)
        + kn  # seq (uint8)
    )
    return ((size + 15) // 16) * 16


def compute_gls_tabu_smem_bytes(k: int, n: int, bdim: int = BLOCK_THREADS) -> int:
    """Exact dynamic SMEM byte count for p70_gls_tabu_kernel (pen_lut[512] + W_ev[total_ev])."""
    kn = k * n
    total_ev = k * (n - 1) + (k * (k - 1) // 2) * (2 * n - 1)
    size = (
        512 * 8  # pen_lut
        + 2 * bdim * 8  # s_red_ll + s_mv_score
        + 5 * bdim * 4  # s_red_i (3*bdim) + s_mv_idx + s_mv_dabove
        + kn * 4  # tabu_until
        + 3 * total_ev * 2  # R_re + R_im + W_ev (int16/uint16)
        + 2 * (n - 1) * 2  # S_re + S_im
        + kn  # seq
    )
    return ((size + 15) // 16) * 16


def compute_gibbs_pt_smem_bytes(k: int, n: int) -> int:
    """Exact compact SMEM byte count for single-warp p70_gibbs_pt_kernel (no 5 KiB LUT copy!)."""
    kn = k * n
    total_ev = k * (n - 1) + (k * (k - 1) // 2) * (2 * n - 1)
    size = (
        512 * 4  # hist
        + 2 * total_ev * 2  # R_re + R_im
        + 2 * (n - 1) * 2  # S_re + S_im
        + kn  # seq
    )
    return ((size + 15) // 16) * 16


def compute_pt_sa_smem_bytes(k: int, n: int) -> int:
    """Exact dynamic SMEM byte count for p70_pt_sa_kernel (64 threads/replica)."""
    kn = k * n
    total_ev = k * (n - 1) + (k * (k - 1) // 2) * (2 * n - 1)
    size = (
        512 * 8  # pen_lut
        + 8 * 8  # s_warp_dpen + s_warp_dE
        + 256 * 4  # exp_lut
        + 512 * 4  # hist
        + 2 * total_ev * 2  # R_re + R_im
        + 2 * (n - 1) * 2  # S_re + S_im
        + kn  # seq
    )
    return ((size + 15) // 16) * 16


def build_exp_lut() -> np.ndarray:
    """Build 256-entry fixed-point uint32 exp(-u/16) * (2^32 - 1) table on host."""
    u = np.arange(256, dtype=np.float64)
    vals = np.rint(4294967295.0 * np.exp(-u / 16.0))
    return np.clip(vals, 0, 4294967295).astype(np.uint32)


def build_pen_lut(
    *,
    target_m: int,
    mode: str = "lp_hinge",
    lp_exp: float = 4.0,
    w_hinge2: int = 800,
    w_hinge1: int = 8000,
    w_tie: int = 4000,
    lp_scale: float = 6000.0,
) -> np.ndarray:
    """Build 512-entry exact int64 penalty lookup table for p70_pt_sa_kernel."""
    lut = np.zeros(512, dtype=np.int64)
    tm = max(1, int(target_m))
    for sq in range(512):
        if mode == "polish_ce":
            if sq > tm:
                exc = sq - tm
                lut[sq] = w_tie + w_hinge1 * exc + w_hinge2 * exc * exc
            elif sq == tm:
                lut[sq] = w_tie
            else:
                lut[sq] = 0
        elif mode == "lp_smooth":
            # Pure smooth L_{2*lp_exp} potential on |R|^2: round(lp_scale * (sq / tm)^lp_exp)
            val = lp_scale * ((float(sq) / float(tm)) ** lp_exp)
            lut[sq] = int(min(10**13, round(val)))
        else:
            # Hybrid smooth sub-threshold pressure + sharp target hinge
            base = int(round((lp_scale * 0.15) * ((float(sq) / float(tm)) ** lp_exp))) if sq <= tm else 0
            if sq > tm:
                exc = sq - tm
                base_tm = int(round(lp_scale * 0.15))
                lut[sq] = base_tm + w_tie + w_hinge1 * exc + w_hinge2 * exc * exc
            elif sq == tm:
                lut[sq] = base + w_tie
            else:
                lut[sq] = base
    return lut


def _locate_nvrtc_dir() -> Path:
    env_dir = os.environ.get("NVRTC_DIR")
    if env_dir:
        p = Path(env_dir)
        if (p / "nvrtc64_130_0.dll").exists():
            return p
    local_app = os.environ.get("LOCALAPPDATA", "")
    cand = Path(local_app) / "Programs" / "Ollama" / "lib" / "ollama" / "cuda_v13"
    if (cand / "nvrtc64_130_0.dll").exists():
        return cand
    raise FileNotFoundError(
        "Could not locate nvrtc64_130_0.dll. Set NVRTC_DIR or install Ollama CUDA v13 runtime."
    )


@dataclass
class GpuBatchState:
    cur_seqs: np.ndarray  # (n_rep, K, N) uint8
    best_seqs: np.ndarray  # (n_rep, K, N) uint8
    best_M: np.ndarray  # (n_rep,) int32
    best_C: np.ndarray  # (n_rep,) int32
    best_E: np.ndarray  # (n_rep,) int64
    rep_target_m: np.ndarray  # (n_rep,) int32
    rng_states: np.ndarray  # (n_rep,) uint64


class CudaP70Engine:
    """Persistent zero-toolkit NVRTC 13.0 + CUDA Driver API handle for p70_smem_sm89.cu."""

    def __init__(self, cu_path: Path | None = None) -> None:
        win_dll: Any = getattr(ctypes, "WinDLL", None)
        if win_dll is None:
            raise RuntimeError("CudaP70Engine supports Windows NVRTC/nvcuda.dll only.")
        self.cu_path = cu_path or default_cu_path()
        audit = audit_cuda_source_static(self.cu_path)
        if not audit["zero_include_ok"] or not audit["zero_float_ok"]:
            raise RuntimeError(f"CUDA source failed Mechanical Wall static audit: {audit}")

        nvrtc_dir = _locate_nvrtc_dir()
        kernel32: Any = win_dll("kernel32", use_last_error=True)
        kernel32.SetDllDirectoryA.argtypes = [ctypes.c_char_p]
        kernel32.SetDllDirectoryA.restype = ctypes.c_int
        kernel32.SetDllDirectoryA(str(nvrtc_dir).encode("ascii"))
        os.environ["PATH"] = str(nvrtc_dir) + os.pathsep + os.environ.get("PATH", "")

        self._h_builtins: Any = win_dll(str(nvrtc_dir / "nvrtc-builtins64_130.dll"))
        self._nvrtc: Any = win_dll(str(nvrtc_dir / "nvrtc64_130_0.dll"))
        self._cuda: Any = win_dll("nvcuda.dll")
        self._bind_signatures()

        self._check_cu(self._cuda.cuInit(0), "cuInit")
        dev = CUdevice()
        self._check_cu(self._cuda.cuDeviceGet(ctypes.byref(dev), 0), "cuDeviceGet")
        name_buf = ctypes.create_string_buffer(256)
        self._check_cu(self._cuda.cuDeviceGetName(name_buf, 256, dev), "cuDeviceGetName")
        self.device_name = name_buf.value.decode("utf-8", errors="replace")

        self._ctx = CUcontext()
        self._check_cu(self._cuda.cuCtxCreate_v2(ctypes.byref(self._ctx), 0, dev), "cuCtxCreate_v2")
        self._closed = False

        cubin = self._compile_cubin(self.cu_path.read_text(encoding="utf-8"))
        self._mod = CUmodule()
        self._check_cu(self._cuda.cuModuleLoadData(ctypes.byref(self._mod), cubin), "cuModuleLoadData")

        self._fn_verify = CUfunction()
        self._fn_tabu = CUfunction()
        self._fn_pt_sa = CUfunction()
        self._fn_gls = CUfunction()
        self._fn_gibbs = CUfunction()
        self._fn_lex_gibbs = CUfunction()
        self._check_cu(
            self._cuda.cuModuleGetFunction(
                ctypes.byref(self._fn_verify), self._mod, b"p70_verify_delta_kernel"
            ),
            "cuModuleGetFunction(p70_verify_delta_kernel)",
        )
        self._check_cu(
            self._cuda.cuModuleGetFunction(
                ctypes.byref(self._fn_tabu), self._mod, b"p70_tabu_pt_kernel"
            ),
            "cuModuleGetFunction(p70_tabu_pt_kernel)",
        )
        self._check_cu(
            self._cuda.cuModuleGetFunction(
                ctypes.byref(self._fn_pt_sa), self._mod, b"p70_pt_sa_kernel"
            ),
            "cuModuleGetFunction(p70_pt_sa_kernel)",
        )
        self._check_cu(
            self._cuda.cuModuleGetFunction(
                ctypes.byref(self._fn_gls), self._mod, b"p70_gls_tabu_kernel"
            ),
            "cuModuleGetFunction(p70_gls_tabu_kernel)",
        )
        self._check_cu(
            self._cuda.cuModuleGetFunction(
                ctypes.byref(self._fn_gibbs), self._mod, b"p70_gibbs_pt_kernel"
            ),
            "cuModuleGetFunction(p70_gibbs_pt_kernel)",
        )
        self._check_cu(
            self._cuda.cuModuleGetFunction(
                ctypes.byref(self._fn_lex_gibbs), self._mod, b"p70_lex_gibbs_pt_kernel"
            ),
            "cuModuleGetFunction(p70_lex_gibbs_pt_kernel)",
        )
        self._check_cu(
            self._cuda.cuFuncSetAttribute(
                self._fn_tabu, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, OPTIN_SMEM_LIMIT
            ),
            "cuFuncSetAttribute(p70_tabu_pt_kernel)",
        )
        self._check_cu(
            self._cuda.cuFuncSetAttribute(
                self._fn_pt_sa, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, OPTIN_SMEM_LIMIT
            ),
            "cuFuncSetAttribute(p70_pt_sa_kernel)",
        )
        self._check_cu(
            self._cuda.cuFuncSetAttribute(
                self._fn_gls, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, OPTIN_SMEM_LIMIT
            ),
            "cuFuncSetAttribute(p70_gls_tabu_kernel)",
        )
        self._check_cu(
            self._cuda.cuFuncSetAttribute(
                self._fn_gibbs, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, OPTIN_SMEM_LIMIT
            ),
            "cuFuncSetAttribute(p70_gibbs_pt_kernel)",
        )
        self._check_cu(
            self._cuda.cuFuncSetAttribute(
                self._fn_lex_gibbs, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, OPTIN_SMEM_LIMIT
            ),
            "cuFuncSetAttribute(p70_lex_gibbs_pt_kernel)",
        )
        self._exp_lut_host = build_exp_lut()

    def _bind_signatures(self) -> None:
        n = self._nvrtc
        n.nvrtcCreateProgram.argtypes = [
            ctypes.POINTER(nvrtcProgram),
            ctypes.c_char_p,
            ctypes.c_char_p,
            ctypes.c_int,
            ctypes.c_void_p,
            ctypes.c_void_p,
        ]
        n.nvrtcCreateProgram.restype = ctypes.c_int
        n.nvrtcCompileProgram.argtypes = [nvrtcProgram, ctypes.c_int, ctypes.POINTER(ctypes.c_char_p)]
        n.nvrtcCompileProgram.restype = ctypes.c_int
        n.nvrtcGetProgramLogSize.argtypes = [nvrtcProgram, ctypes.POINTER(ctypes.c_size_t)]
        n.nvrtcGetProgramLogSize.restype = ctypes.c_int
        n.nvrtcGetProgramLog.argtypes = [nvrtcProgram, ctypes.c_char_p]
        n.nvrtcGetProgramLog.restype = ctypes.c_int
        n.nvrtcGetCUBINSize.argtypes = [nvrtcProgram, ctypes.POINTER(ctypes.c_size_t)]
        n.nvrtcGetCUBINSize.restype = ctypes.c_int
        n.nvrtcGetCUBIN.argtypes = [nvrtcProgram, ctypes.c_char_p]
        n.nvrtcGetCUBIN.restype = ctypes.c_int
        n.nvrtcDestroyProgram.argtypes = [ctypes.POINTER(nvrtcProgram)]
        n.nvrtcDestroyProgram.restype = ctypes.c_int

        c = self._cuda
        c.cuInit.argtypes = [ctypes.c_uint]
        c.cuInit.restype = ctypes.c_int
        c.cuDeviceGet.argtypes = [ctypes.POINTER(CUdevice), ctypes.c_int]
        c.cuDeviceGet.restype = ctypes.c_int
        c.cuDeviceGetName.argtypes = [ctypes.c_char_p, ctypes.c_int, CUdevice]
        c.cuDeviceGetName.restype = ctypes.c_int
        c.cuCtxCreate_v2.argtypes = [ctypes.POINTER(CUcontext), ctypes.c_uint, CUdevice]
        c.cuCtxCreate_v2.restype = ctypes.c_int
        c.cuCtxDestroy_v2.argtypes = [CUcontext]
        c.cuCtxDestroy_v2.restype = ctypes.c_int
        c.cuCtxSynchronize.argtypes = []
        c.cuCtxSynchronize.restype = ctypes.c_int
        c.cuModuleLoadData.argtypes = [ctypes.POINTER(CUmodule), ctypes.c_char_p]
        c.cuModuleLoadData.restype = ctypes.c_int
        c.cuModuleGetFunction.argtypes = [ctypes.POINTER(CUfunction), CUmodule, ctypes.c_char_p]
        c.cuModuleGetFunction.restype = ctypes.c_int
        c.cuFuncSetAttribute.argtypes = [CUfunction, ctypes.c_int, ctypes.c_int]
        c.cuFuncSetAttribute.restype = ctypes.c_int
        c.cuMemAlloc_v2.argtypes = [ctypes.POINTER(CUdeviceptr), ctypes.c_size_t]
        c.cuMemAlloc_v2.restype = ctypes.c_int
        c.cuMemFree_v2.argtypes = [CUdeviceptr]
        c.cuMemFree_v2.restype = ctypes.c_int
        c.cuMemcpyHtoD_v2.argtypes = [CUdeviceptr, ctypes.c_void_p, ctypes.c_size_t]
        c.cuMemcpyHtoD_v2.restype = ctypes.c_int
        c.cuMemcpyDtoH_v2.argtypes = [ctypes.c_void_p, CUdeviceptr, ctypes.c_size_t]
        c.cuMemcpyDtoH_v2.restype = ctypes.c_int
        c.cuLaunchKernel.argtypes = [
            CUfunction,
            ctypes.c_uint,
            ctypes.c_uint,
            ctypes.c_uint,
            ctypes.c_uint,
            ctypes.c_uint,
            ctypes.c_uint,
            ctypes.c_uint,
            CUstream,
            ctypes.POINTER(ctypes.c_void_p),
            ctypes.c_void_p,
        ]
        c.cuLaunchKernel.restype = ctypes.c_int

    @staticmethod
    def _check_cu(rc: int, label: str) -> None:
        if rc != 0:
            raise RuntimeError(f"CUDA Driver error in {label}: code={rc}")

    def _compile_cubin(self, src: str) -> bytes:
        prog = nvrtcProgram()
        rc = self._nvrtc.nvrtcCreateProgram(
            ctypes.byref(prog), src.encode("utf-8"), b"p70_smem_sm89.cu", 0, None, None
        )
        if rc != 0:
            raise RuntimeError(f"nvrtcCreateProgram failed: code={rc}")
        try:
            opts = (ctypes.c_char_p * 1)(b"--gpu-architecture=sm_89")
            rc = self._nvrtc.nvrtcCompileProgram(prog, 1, opts)
            log_sz = ctypes.c_size_t()
            self._nvrtc.nvrtcGetProgramLogSize(prog, ctypes.byref(log_sz))
            log_text = ""
            if log_sz.value > 1:
                buf = ctypes.create_string_buffer(log_sz.value)
                self._nvrtc.nvrtcGetProgramLog(prog, buf)
                log_text = buf.value.decode("utf-8", errors="replace")
            if rc != 0:
                raise RuntimeError(f"NVRTC compilation failed (rc={rc}):\n{log_text}")
            cubin_sz = ctypes.c_size_t()
            self._nvrtc.nvrtcGetCUBINSize(prog, ctypes.byref(cubin_sz))
            cubin_buf = ctypes.create_string_buffer(cubin_sz.value)
            self._nvrtc.nvrtcGetCUBIN(prog, cubin_buf)
            return cubin_buf.raw
        finally:
            self._nvrtc.nvrtcDestroyProgram(ctypes.byref(prog))

    def _alloc_htod(self, arr: np.ndarray) -> CUdeviceptr:
        arr_c = np.ascontiguousarray(arr)
        dptr = CUdeviceptr()
        nbytes = max(8, arr_c.nbytes)
        self._check_cu(self._cuda.cuMemAlloc_v2(ctypes.byref(dptr), nbytes), "cuMemAlloc")
        self._check_cu(self._cuda.cuMemcpyHtoD_v2(dptr, arr_c.ctypes.data, arr_c.nbytes), "cuMemcpyHtoD")
        return dptr

    def _alloc(self, nbytes: int) -> CUdeviceptr:
        dptr = CUdeviceptr()
        self._check_cu(self._cuda.cuMemAlloc_v2(ctypes.byref(dptr), max(8, nbytes)), "cuMemAlloc")
        return dptr

    def _dtoh(self, dptr: CUdeviceptr, out: np.ndarray) -> None:
        self._check_cu(self._cuda.cuMemcpyDtoH_v2(out.ctypes.data, dptr, out.nbytes), "cuMemcpyDtoH")

    def _free_all(self, ptrs: Sequence[CUdeviceptr]) -> None:
        for p in ptrs:
            if p.value:
                self._cuda.cuMemFree_v2(p)

    def close(self) -> None:
        if not self._closed:
            self._cuda.cuCtxDestroy_v2(self._ctx)
            self._closed = True

    def __enter__(self) -> CudaP70Engine:
        return self

    def __exit__(self, *_exc: object) -> None:
        self.close()

    def run_delta_oracle(
        self,
        init_sequences: Sequence[str],
        moves_k: np.ndarray,
        moves_t: np.ndarray,
        moves_p: np.ndarray,
    ) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, tuple[str, ...]]:
        """Execute deterministic move sequence on GPU using SMEM O(N)-delta updates."""
        rows = parse_sequences(init_sequences, require_row0_zero=True)
        k = len(rows)
        n = len(rows[0])
        n_moves = int(len(moves_k))

        seq_arr = np.array(rows, dtype=np.uint8).reshape(-1)
        mk = np.ascontiguousarray(moves_k, dtype=np.int32)
        mt = np.ascontiguousarray(moves_t, dtype=np.int32)
        mp = np.ascontiguousarray(moves_p, dtype=np.int32)

        out_m = np.empty(n_moves, dtype=np.int32)
        out_c = np.empty(n_moves, dtype=np.int32)
        out_e = np.empty(n_moves, dtype=np.int64)
        out_de = np.empty(n_moves, dtype=np.int64)

        d_seq = self._alloc_htod(seq_arr)
        d_mk = self._alloc_htod(mk)
        d_mt = self._alloc_htod(mt)
        d_mp = self._alloc_htod(mp)
        d_m = self._alloc(out_m.nbytes)
        d_c = self._alloc(out_c.nbytes)
        d_e = self._alloc(out_e.nbytes)
        d_de = self._alloc(out_de.nbytes)
        ptrs = (d_seq, d_mk, d_mt, d_mp, d_m, d_c, d_e, d_de)
        try:
            a_k = ctypes.c_int(k)
            a_n = ctypes.c_int(n)
            a_nm = ctypes.c_int(n_moves)
            params = (ctypes.c_void_p * 11)(
                ctypes.addressof(a_k),
                ctypes.addressof(a_n),
                ctypes.addressof(a_nm),
                ctypes.addressof(d_seq),
                ctypes.addressof(d_mk),
                ctypes.addressof(d_mt),
                ctypes.addressof(d_mp),
                ctypes.addressof(d_m),
                ctypes.addressof(d_c),
                ctypes.addressof(d_e),
                ctypes.addressof(d_de),
            )
            smem_bytes = compute_verify_smem_bytes(k, n, BLOCK_THREADS)
            self._check_cu(
                self._cuda.cuLaunchKernel(
                    self._fn_verify,
                    1,
                    1,
                    1,
                    BLOCK_THREADS,
                    1,
                    1,
                    smem_bytes,
                    None,
                    params,
                    None,
                ),
                "cuLaunchKernel(p70_verify_delta_kernel)",
            )
            self._check_cu(self._cuda.cuCtxSynchronize(), "cuCtxSynchronize")
            self._dtoh(d_m, out_m)
            self._dtoh(d_c, out_c)
            self._dtoh(d_e, out_e)
            self._dtoh(d_de, out_de)
            final_seq = np.empty_like(seq_arr)
            self._dtoh(d_seq, final_seq)
            final_rows = final_seq.reshape(k, n)
            final_cb = tuple("".join(str(int(p)) for p in r) for r in final_rows)
            return out_m, out_c, out_e, out_de, final_cb
        finally:
            self._free_all(ptrs)

    def run_tabu_pt_round(
        self,
        state: GpuBatchState,
        *,
        n_steps: int,
        init_target_m: int,
        noise_scales: np.ndarray,
        mode_polish_ce: bool = False,
        tabu_tenure_base: int = 12,
        kick_stagnation: int = 320,
        w_hinge2: int = 128,
        w_hinge1: int = 64,
        w_tie: int = 8,
        w_energy: int = 1,
    ) -> GpuBatchState:
        """Run one WDDM-safe GPU Tabu+PT batch across all replicas in `state`."""
        n_rep, k, n = state.cur_seqs.shape
        cur_flat = np.ascontiguousarray(state.cur_seqs, dtype=np.uint8).reshape(-1)
        best_flat = np.ascontiguousarray(state.best_seqs, dtype=np.uint8).reshape(-1)
        bm = np.ascontiguousarray(state.best_M, dtype=np.int32)
        bc = np.ascontiguousarray(state.best_C, dtype=np.int32)
        be = np.ascontiguousarray(state.best_E, dtype=np.int64)
        tm = np.ascontiguousarray(state.rep_target_m, dtype=np.int32)
        ns = np.ascontiguousarray(noise_scales, dtype=np.int32)
        rs = np.ascontiguousarray(state.rng_states, dtype=np.uint64)

        d_cur = self._alloc_htod(cur_flat)
        d_best = self._alloc_htod(best_flat)
        d_bm = self._alloc_htod(bm)
        d_bc = self._alloc_htod(bc)
        d_be = self._alloc_htod(be)
        d_tm = self._alloc_htod(tm)
        d_ns = self._alloc_htod(ns)
        d_rs = self._alloc_htod(rs)
        ptrs = (d_cur, d_best, d_bm, d_bc, d_be, d_tm, d_ns, d_rs)
        try:
            a_k = ctypes.c_int(k)
            a_n = ctypes.c_int(n)
            a_steps = ctypes.c_int(n_steps)
            a_itm = ctypes.c_int(init_target_m)
            a_pol = ctypes.c_int(1 if mode_polish_ce else 0)
            a_tt = ctypes.c_int(tabu_tenure_base)
            a_ks = ctypes.c_int(kick_stagnation)
            a_wh2 = ctypes.c_int(w_hinge2)
            a_wh1 = ctypes.c_int(w_hinge1)
            a_wt = ctypes.c_int(w_tie)
            a_we = ctypes.c_int(w_energy)

            params = (ctypes.c_void_p * 19)(
                ctypes.addressof(a_k),
                ctypes.addressof(a_n),
                ctypes.addressof(a_steps),
                ctypes.addressof(a_itm),
                ctypes.addressof(a_pol),
                ctypes.addressof(a_tt),
                ctypes.addressof(a_ks),
                ctypes.addressof(a_wh2),
                ctypes.addressof(a_wh1),
                ctypes.addressof(a_wt),
                ctypes.addressof(a_we),
                ctypes.addressof(d_cur),
                ctypes.addressof(d_best),
                ctypes.addressof(d_bm),
                ctypes.addressof(d_bc),
                ctypes.addressof(d_be),
                ctypes.addressof(d_tm),
                ctypes.addressof(d_ns),
                ctypes.addressof(d_rs),
            )
            smem_bytes = compute_tabu_smem_bytes(k, n, BLOCK_THREADS)
            if smem_bytes > OPTIN_SMEM_LIMIT:
                raise ValueError(f"SMEM requirement {smem_bytes} B exceeds 96 KiB limit")
            self._check_cu(
                self._cuda.cuLaunchKernel(
                    self._fn_tabu,
                    n_rep,
                    1,
                    1,
                    BLOCK_THREADS,
                    1,
                    1,
                    smem_bytes,
                    None,
                    params,
                    None,
                ),
                "cuLaunchKernel(p70_tabu_pt_kernel)",
            )
            self._check_cu(self._cuda.cuCtxSynchronize(), "cuCtxSynchronize")
            self._dtoh(d_cur, cur_flat)
            self._dtoh(d_best, best_flat)
            self._dtoh(d_bm, bm)
            self._dtoh(d_bc, bc)
            self._dtoh(d_be, be)
            self._dtoh(d_tm, tm)
            self._dtoh(d_rs, rs)
            return GpuBatchState(
                cur_seqs=cur_flat.reshape(n_rep, k, n),
                best_seqs=best_flat.reshape(n_rep, k, n),
                best_M=bm,
                best_C=bc,
                best_E=be,
                rep_target_m=tm,
                rng_states=rs,
            )
        finally:
            self._free_all(ptrs)

    def run_pt_sa_round(
        self,
        state: GpuBatchState,
        *,
        n_steps: int,
        pen_lut: np.ndarray,
        temperatures: np.ndarray,
        w_energy: int = 1,
        conflict_tm: int = 0,
    ) -> tuple[GpuBatchState, np.ndarray]:
        """Run ultra-fast 64-thread/replica Exact-Integer Parallel Tempering Metropolis-Hastings SA."""
        n_rep, k, n = state.cur_seqs.shape
        cur_flat = np.ascontiguousarray(state.cur_seqs, dtype=np.uint8).reshape(-1)
        best_flat = np.ascontiguousarray(state.best_seqs, dtype=np.uint8).reshape(-1)
        bm = np.ascontiguousarray(state.best_M, dtype=np.int32)
        bc = np.ascontiguousarray(state.best_C, dtype=np.int32)
        be = np.ascontiguousarray(state.best_E, dtype=np.int64)
        rs = np.ascontiguousarray(state.rng_states, dtype=np.uint64)
        plut = np.ascontiguousarray(pen_lut, dtype=np.int64)
        if plut.shape != (512,):
            raise ValueError(f"pen_lut must have shape (512,), got {plut.shape}")
        temps = np.asarray(temperatures, dtype=np.float64)
        beta_q24 = np.where(
            temps > 1e-9, np.rint((1 << 24) / np.maximum(temps, 1e-9)), 0.0
        ).astype(np.int64)
        out_pot = np.empty(n_rep, dtype=np.int64)

        d_plut = self._alloc_htod(plut)
        d_elut = self._alloc_htod(self._exp_lut_host)
        d_beta = self._alloc_htod(beta_q24)
        d_cur = self._alloc_htod(cur_flat)
        d_best = self._alloc_htod(best_flat)
        d_bm = self._alloc_htod(bm)
        d_bc = self._alloc_htod(bc)
        d_be = self._alloc_htod(be)
        d_pot = self._alloc(out_pot.nbytes)
        d_rs = self._alloc_htod(rs)
        ptrs = (d_plut, d_elut, d_beta, d_cur, d_best, d_bm, d_bc, d_be, d_pot, d_rs)
        try:
            a_k = ctypes.c_int(k)
            a_n = ctypes.c_int(n)
            a_steps = ctypes.c_int(n_steps)
            a_we = ctypes.c_int(w_energy)
            a_ctm = ctypes.c_int(conflict_tm)
            params = (ctypes.c_void_p * 15)(
                ctypes.addressof(a_k),
                ctypes.addressof(a_n),
                ctypes.addressof(a_steps),
                ctypes.addressof(a_we),
                ctypes.addressof(a_ctm),
                ctypes.addressof(d_plut),
                ctypes.addressof(d_elut),
                ctypes.addressof(d_beta),
                ctypes.addressof(d_cur),
                ctypes.addressof(d_best),
                ctypes.addressof(d_bm),
                ctypes.addressof(d_bc),
                ctypes.addressof(d_be),
                ctypes.addressof(d_pot),
                ctypes.addressof(d_rs),
            )
            smem_bytes = compute_pt_sa_smem_bytes(k, n)
            if smem_bytes > OPTIN_SMEM_LIMIT:
                raise ValueError(f"PT-SA SMEM requirement {smem_bytes} B exceeds 96 KiB limit")
            self._check_cu(
                self._cuda.cuLaunchKernel(
                    self._fn_pt_sa,
                    n_rep,
                    1,
                    1,
                    SA_BLOCK_THREADS,
                    1,
                    1,
                    smem_bytes,
                    None,
                    params,
                    None,
                ),
                "cuLaunchKernel(p70_pt_sa_kernel)",
            )
            self._check_cu(self._cuda.cuCtxSynchronize(), "cuCtxSynchronize")
            self._dtoh(d_cur, cur_flat)
            self._dtoh(d_best, best_flat)
            self._dtoh(d_bm, bm)
            self._dtoh(d_bc, bc)
            self._dtoh(d_be, be)
            self._dtoh(d_pot, out_pot)
            self._dtoh(d_rs, rs)
            new_state = GpuBatchState(
                cur_seqs=cur_flat.reshape(n_rep, k, n),
                best_seqs=best_flat.reshape(n_rep, k, n),
                best_M=bm,
                best_C=bc,
                best_E=be,
                rep_target_m=state.rep_target_m.copy(),
                rng_states=rs,
            )
            return new_state, out_pot
        finally:
            self._free_all(ptrs)

    def run_gibbs_pt_round(
        self,
        state: GpuBatchState,
        *,
        n_steps: int,
        pen_lut: np.ndarray,
        temperatures: np.ndarray,
        w_energy: int = 0,
    ) -> tuple[GpuBatchState, np.ndarray]:
        """Run single-warp (32-thread) 4-state Gibbs/Heat-Bath Parallel Tempering kernel."""
        n_rep, k, n = state.cur_seqs.shape
        cur_flat = np.ascontiguousarray(state.cur_seqs, dtype=np.uint8).reshape(-1)
        best_flat = np.ascontiguousarray(state.best_seqs, dtype=np.uint8).reshape(-1)
        bm = np.ascontiguousarray(state.best_M, dtype=np.int32)
        bc = np.ascontiguousarray(state.best_C, dtype=np.int32)
        be = np.ascontiguousarray(state.best_E, dtype=np.int64)
        rs = np.ascontiguousarray(state.rng_states, dtype=np.uint64)
        plut = np.ascontiguousarray(pen_lut, dtype=np.int64)
        if plut.shape != (512,):
            raise ValueError(f"pen_lut must have shape (512,), got {plut.shape}")
        temps = np.asarray(temperatures, dtype=np.float64)
        beta_q24 = np.where(
            temps > 1e-9, np.rint((1 << 24) / np.maximum(temps, 1e-9)), 0.0
        ).astype(np.int64)
        out_pot = np.empty(n_rep, dtype=np.int64)

        d_plut = self._alloc_htod(plut)
        d_elut = self._alloc_htod(self._exp_lut_host)
        d_beta = self._alloc_htod(beta_q24)
        d_cur = self._alloc_htod(cur_flat)
        d_best = self._alloc_htod(best_flat)
        d_bm = self._alloc_htod(bm)
        d_bc = self._alloc_htod(bc)
        d_be = self._alloc_htod(be)
        d_pot = self._alloc(out_pot.nbytes)
        d_rs = self._alloc_htod(rs)
        ptrs = (d_plut, d_elut, d_beta, d_cur, d_best, d_bm, d_bc, d_be, d_pot, d_rs)
        try:
            a_k = ctypes.c_int(k)
            a_n = ctypes.c_int(n)
            a_steps = ctypes.c_int(n_steps)
            a_we = ctypes.c_int(w_energy)
            params = (ctypes.c_void_p * 14)(
                ctypes.addressof(a_k),
                ctypes.addressof(a_n),
                ctypes.addressof(a_steps),
                ctypes.addressof(a_we),
                ctypes.addressof(d_plut),
                ctypes.addressof(d_elut),
                ctypes.addressof(d_beta),
                ctypes.addressof(d_cur),
                ctypes.addressof(d_best),
                ctypes.addressof(d_bm),
                ctypes.addressof(d_bc),
                ctypes.addressof(d_be),
                ctypes.addressof(d_pot),
                ctypes.addressof(d_rs),
            )
            smem_bytes = compute_gibbs_pt_smem_bytes(k, n)
            if smem_bytes > OPTIN_SMEM_LIMIT:
                raise ValueError(f"Gibbs-PT SMEM requirement {smem_bytes} B exceeds 96 KiB limit")
            self._check_cu(
                self._cuda.cuLaunchKernel(
                    self._fn_gibbs,
                    n_rep,
                    1,
                    1,
                    GIBBS_BLOCK_THREADS,
                    1,
                    1,
                    smem_bytes,
                    None,
                    params,
                    None,
                ),
                "cuLaunchKernel(p70_gibbs_pt_kernel)",
            )
            self._check_cu(self._cuda.cuCtxSynchronize(), "cuCtxSynchronize")
            self._dtoh(d_cur, cur_flat)
            self._dtoh(d_best, best_flat)
            self._dtoh(d_bm, bm)
            self._dtoh(d_bc, bc)
            self._dtoh(d_be, be)
            self._dtoh(d_pot, out_pot)
            self._dtoh(d_rs, rs)
            new_state = GpuBatchState(
                cur_seqs=cur_flat.reshape(n_rep, k, n),
                best_seqs=best_flat.reshape(n_rep, k, n),
                best_M=bm,
                best_C=bc,
                best_E=be,
                rep_target_m=state.rep_target_m.copy(),
                rng_states=rs,
            )
            return new_state, out_pot
        finally:
            self._free_all(ptrs)

    def run_lex_gibbs_pt_round(
        self,
        state: GpuBatchState,
        *,
        n_steps: int,
        w_M: int,
        w_C: int,
        temperatures: np.ndarray,
        pen_lut: np.ndarray | None = None,
        w_energy: int = 0,
    ) -> tuple[GpuBatchState, np.ndarray]:
        """Run single-warp exact-lexicographic (w_M*M + w_C*C + pen_lut + w_E*E) 4-state Gibbs PT."""
        n_rep, k, n = state.cur_seqs.shape
        cur_flat = np.ascontiguousarray(state.cur_seqs, dtype=np.uint8).reshape(-1)
        best_flat = np.ascontiguousarray(state.best_seqs, dtype=np.uint8).reshape(-1)
        bm = np.ascontiguousarray(state.best_M, dtype=np.int32)
        bc = np.ascontiguousarray(state.best_C, dtype=np.int32)
        be = np.ascontiguousarray(state.best_E, dtype=np.int64)
        rs = np.ascontiguousarray(state.rng_states, dtype=np.uint64)
        plut = (
            np.zeros(512, dtype=np.int64)
            if pen_lut is None
            else np.ascontiguousarray(pen_lut, dtype=np.int64)
        )
        if plut.shape != (512,):
            raise ValueError(f"pen_lut must have shape (512,), got {plut.shape}")
        temps = np.asarray(temperatures, dtype=np.float64)
        beta_q24 = np.where(
            temps > 1e-9, np.rint((1 << 24) / np.maximum(temps, 1e-9)), 0.0
        ).astype(np.int64)
        out_pot = np.empty(n_rep, dtype=np.int64)

        d_plut = self._alloc_htod(plut)
        d_elut = self._alloc_htod(self._exp_lut_host)
        d_beta = self._alloc_htod(beta_q24)
        d_cur = self._alloc_htod(cur_flat)
        d_best = self._alloc_htod(best_flat)
        d_bm = self._alloc_htod(bm)
        d_bc = self._alloc_htod(bc)
        d_be = self._alloc_htod(be)
        d_pot = self._alloc(out_pot.nbytes)
        d_rs = self._alloc_htod(rs)
        ptrs = (d_plut, d_elut, d_beta, d_cur, d_best, d_bm, d_bc, d_be, d_pot, d_rs)
        try:
            a_k = ctypes.c_int(k)
            a_n = ctypes.c_int(n)
            a_steps = ctypes.c_int(n_steps)
            a_wm = ctypes.c_int(w_M)
            a_wc = ctypes.c_int(w_C)
            a_we = ctypes.c_int(w_energy)
            params = (ctypes.c_void_p * 16)(
                ctypes.addressof(a_k),
                ctypes.addressof(a_n),
                ctypes.addressof(a_steps),
                ctypes.addressof(a_wm),
                ctypes.addressof(a_wc),
                ctypes.addressof(a_we),
                ctypes.addressof(d_plut),
                ctypes.addressof(d_elut),
                ctypes.addressof(d_beta),
                ctypes.addressof(d_cur),
                ctypes.addressof(d_best),
                ctypes.addressof(d_bm),
                ctypes.addressof(d_bc),
                ctypes.addressof(d_be),
                ctypes.addressof(d_pot),
                ctypes.addressof(d_rs),
            )
            smem_bytes = compute_gibbs_pt_smem_bytes(k, n)
            if smem_bytes > OPTIN_SMEM_LIMIT:
                raise ValueError(f"Lex-Gibbs-PT SMEM requirement {smem_bytes} B exceeds 96 KiB limit")
            self._check_cu(
                self._cuda.cuLaunchKernel(
                    self._fn_lex_gibbs,
                    n_rep,
                    1,
                    1,
                    GIBBS_BLOCK_THREADS,
                    1,
                    1,
                    smem_bytes,
                    None,
                    params,
                    None,
                ),
                "cuLaunchKernel(p70_lex_gibbs_pt_kernel)",
            )
            self._check_cu(self._cuda.cuCtxSynchronize(), "cuCtxSynchronize")
            self._dtoh(d_cur, cur_flat)
            self._dtoh(d_best, best_flat)
            self._dtoh(d_bm, bm)
            self._dtoh(d_bc, bc)
            self._dtoh(d_be, be)
            self._dtoh(d_pot, out_pot)
            self._dtoh(d_rs, rs)
            new_state = GpuBatchState(
                cur_seqs=cur_flat.reshape(n_rep, k, n),
                best_seqs=best_flat.reshape(n_rep, k, n),
                best_M=bm,
                best_C=bc,
                best_E=be,
                rep_target_m=state.rep_target_m.copy(),
                rng_states=rs,
            )
            return new_state, out_pot
        finally:
            self._free_all(ptrs)

    def run_gls_tabu_round(
        self,
        state: GpuBatchState,
        *,
        n_steps: int,
        init_target_m: int,
        pen_lut: np.ndarray,
        mode_polish_ce: bool = False,
        tabu_tenure_base: int = 8,
        decay_period: int = 12,
        w_energy: int = 0,
    ) -> GpuBatchState:
        """Run Primal-Dual Guided Local Search / PAWS Breakout Tabu with SMEM pen_lut[512]."""
        n_rep, k, n = state.cur_seqs.shape
        cur_flat = np.ascontiguousarray(state.cur_seqs, dtype=np.uint8).reshape(-1)
        best_flat = np.ascontiguousarray(state.best_seqs, dtype=np.uint8).reshape(-1)
        bm = np.ascontiguousarray(state.best_M, dtype=np.int32)
        bc = np.ascontiguousarray(state.best_C, dtype=np.int32)
        be = np.ascontiguousarray(state.best_E, dtype=np.int64)
        tm = np.ascontiguousarray(state.rep_target_m, dtype=np.int32)
        rs = np.ascontiguousarray(state.rng_states, dtype=np.uint64)
        plut = np.ascontiguousarray(pen_lut, dtype=np.int64)
        if plut.shape != (512,):
            raise ValueError(f"pen_lut must have shape (512,), got {plut.shape}")

        d_plut = self._alloc_htod(plut)
        d_cur = self._alloc_htod(cur_flat)
        d_best = self._alloc_htod(best_flat)
        d_bm = self._alloc_htod(bm)
        d_bc = self._alloc_htod(bc)
        d_be = self._alloc_htod(be)
        d_tm = self._alloc_htod(tm)
        d_rs = self._alloc_htod(rs)
        ptrs = (d_plut, d_cur, d_best, d_bm, d_bc, d_be, d_tm, d_rs)
        try:
            a_k = ctypes.c_int(k)
            a_n = ctypes.c_int(n)
            a_steps = ctypes.c_int(n_steps)
            a_itm = ctypes.c_int(init_target_m)
            a_pol = ctypes.c_int(1 if mode_polish_ce else 0)
            a_tt = ctypes.c_int(tabu_tenure_base)
            a_dp = ctypes.c_int(decay_period)
            a_we = ctypes.c_int(w_energy)

            params = (ctypes.c_void_p * 16)(
                ctypes.addressof(a_k),
                ctypes.addressof(a_n),
                ctypes.addressof(a_steps),
                ctypes.addressof(a_itm),
                ctypes.addressof(a_pol),
                ctypes.addressof(a_tt),
                ctypes.addressof(a_dp),
                ctypes.addressof(a_we),
                ctypes.addressof(d_plut),
                ctypes.addressof(d_cur),
                ctypes.addressof(d_best),
                ctypes.addressof(d_bm),
                ctypes.addressof(d_bc),
                ctypes.addressof(d_be),
                ctypes.addressof(d_tm),
                ctypes.addressof(d_rs),
            )
            smem_bytes = compute_gls_tabu_smem_bytes(k, n, BLOCK_THREADS)
            if smem_bytes > OPTIN_SMEM_LIMIT:
                raise ValueError(f"GLS-Tabu SMEM requirement {smem_bytes} B exceeds 96 KiB limit")
            self._check_cu(
                self._cuda.cuLaunchKernel(
                    self._fn_gls,
                    n_rep,
                    1,
                    1,
                    BLOCK_THREADS,
                    1,
                    1,
                    smem_bytes,
                    None,
                    params,
                    None,
                ),
                "cuLaunchKernel(p70_gls_tabu_kernel)",
            )
            self._check_cu(self._cuda.cuCtxSynchronize(), "cuCtxSynchronize")
            self._dtoh(d_cur, cur_flat)
            self._dtoh(d_best, best_flat)
            self._dtoh(d_bm, bm)
            self._dtoh(d_bc, bc)
            self._dtoh(d_be, be)
            self._dtoh(d_tm, tm)
            self._dtoh(d_rs, rs)
            return GpuBatchState(
                cur_seqs=cur_flat.reshape(n_rep, k, n),
                best_seqs=best_flat.reshape(n_rep, k, n),
                best_M=bm,
                best_C=bc,
                best_E=be,
                rep_target_m=tm,
                rng_states=rs,
            )
        finally:
            self._free_all(ptrs)


def pt_boltzmann_exchange(
    state: GpuBatchState,
    cur_pots: np.ndarray,
    temperatures: np.ndarray,
    ladder_size: int,
    rng: np.random.Generator,
) -> tuple[GpuBatchState, int]:
    """Exact Metropolis-Hastings Parallel Tempering adjacent-replica swap across all ladders."""
    n_rep = int(state.cur_seqs.shape[0])
    swaps = 0
    parity = int(rng.integers(0, 2))
    for base in range(0, n_rep - ladder_size + 1, ladder_size):
        for j in range(parity, ladder_size - 1, 2):
            i1, i2 = base + j, base + j + 1
            t1, t2 = float(temperatures[i1]), float(temperatures[i2])
            if t1 <= 1e-9 or t2 <= 1e-9:
                # Greedy T=0 chain only pulls strictly lower potential from neighbor
                accept = int(cur_pots[i2]) < int(cur_pots[i1])
            else:
                b1 = 1.0 / t1
                b2 = 1.0 / t2
                delta = (b1 - b2) * (float(cur_pots[i2]) - float(cur_pots[i1]))
                if delta <= 0.0:
                    accept = True
                elif delta > 60.0:
                    accept = False
                else:
                    accept = float(rng.random()) < float(np.exp(-delta))
            if accept:
                tmp = state.cur_seqs[i1].copy()
                state.cur_seqs[i1] = state.cur_seqs[i2]
                state.cur_seqs[i2] = tmp
                p_tmp = cur_pots[i1]
                cur_pots[i1] = cur_pots[i2]
                cur_pots[i2] = p_tmp
                swaps += 1
    return state, swaps


def init_gpu_batch_state(
    seeds: Sequence[Sequence[str]],
    *,
    init_target_m: int,
    rng_seed: int = 20261215,
) -> GpuBatchState:
    """Pack row-0-normalized QPSK seed codebooks into a GpuBatchState."""
    n_rep = len(seeds)
    rows0 = parse_sequences(seeds[0], require_row0_zero=True)
    k, n = len(rows0), len(rows0[0])
    cur = np.empty((n_rep, k, n), dtype=np.uint8)
    for i, cb in enumerate(seeds):
        parsed = parse_sequences(cb, expected_k=k, expected_n=n, require_row0_zero=True)
        cur[i] = np.array(parsed, dtype=np.uint8)
    # Avalanche seed per replica (never linear gid * const alone)
    rng = np.random.default_rng(rng_seed)
    rng_states = rng.integers(1, (1 << 63) - 1, size=n_rep, dtype=np.uint64) | np.uint64(1)
    return GpuBatchState(
        cur_seqs=cur.copy(),
        best_seqs=cur.copy(),
        best_M=np.zeros(n_rep, dtype=np.int32),
        best_C=np.zeros(n_rep, dtype=np.int32),
        best_E=np.zeros(n_rep, dtype=np.int64),
        rep_target_m=np.full(n_rep, init_target_m, dtype=np.int32),
        rng_states=rng_states,
    )


def extract_verified_best(state: GpuBatchState) -> tuple[tuple[str, ...], tuple[int, int, int], int]:
    """Extract global best replica and strictly verify 0-drift parity with pure-Python BigInt scorer."""
    n_rep = int(state.best_M.shape[0])
    best_idx = 0
    best_triple = (int(state.best_M[0]), int(state.best_C[0]), int(state.best_E[0]))
    for i in range(1, n_rep):
        tr = (int(state.best_M[i]), int(state.best_C[i]), int(state.best_E[i]))
        if tr < best_triple:
            best_triple = tr
            best_idx = i

    raw_cb = normalize_row0(
        tuple("".join(str(int(p)) for p in row) for row in state.best_seqs[best_idx])
    )
    big = score_codebook_bigint(raw_cb, require_row0_zero=True)
    if big.triple != best_triple:
        raise AssertionError(
            f"GPU-vs-BigInt drift detected on replica {best_idx}: GPU={best_triple} != BigInt={big.triple}"
        )
    canon = canonicalize_codebook(raw_cb)
    big_canon = score_codebook_bigint(canon, require_row0_zero=True)
    if big_canon.triple != best_triple:
        raise AssertionError("Canonicalization altered exact BigInt score")
    return canon, best_triple, best_idx


def pt_replica_exchange(
    state: GpuBatchState,
    ladder_size: int,
    rng: np.random.Generator,
    *,
    elite_reseed_frac: float = 0.15,
) -> GpuBatchState:
    """Host-side Parallel Tempering exchange + periodic elite crossover/reseed on lagging chains."""
    n_rep = int(state.cur_seqs.shape[0])
    # Adjacent temperature swaps within each ladder group of size `ladder_size`
    for base in range(0, n_rep - ladder_size + 1, ladder_size):
        parity = int(rng.integers(0, 2))
        for j in range(parity, ladder_size - 1, 2):
            i1, i2 = base + j, base + j + 1
            t1 = (int(state.best_M[i1]), int(state.best_C[i1]), int(state.best_E[i1]))
            t2 = (int(state.best_M[i2]), int(state.best_C[i2]), int(state.best_E[i2]))
            # Swap colder chain i1 with hotter chain i2 if hotter chain found strictly better basin
            # or with 25% mixing probability when tied on M
            if t2 < t1 or (t2[0] == t1[0] and rng.random() < 0.25):
                tmp = state.cur_seqs[i1].copy()
                state.cur_seqs[i1] = state.cur_seqs[i2]
                state.cur_seqs[i2] = tmp

    # Reseed worst `elite_reseed_frac` replicas from top elite basins + controlled 3-symbol mutation
    order = sorted(
        range(n_rep),
        key=lambda i: (int(state.best_M[i]), int(state.best_C[i]), int(state.best_E[i])),
    )
    n_reseed = max(1, int(n_rep * elite_reseed_frac))
    elites = order[: max(4, n_reseed)]
    k, n = int(state.cur_seqs.shape[1]), int(state.cur_seqs.shape[2])
    global_best_m = int(state.best_M[order[0]])
    next_ladder = s2s_ladder_below(global_best_m, m_min=1)
    next_target = next_ladder[0] if next_ladder else max(1, global_best_m - 1)

    for idx_w in order[-n_reseed:]:
        src = elites[int(rng.integers(0, len(elites)))]
        cand = state.best_seqs[src].copy()
        n_mut = int(rng.integers(2, 6))
        for _ in range(n_mut):
            rk = int(rng.integers(0, k))
            rt = int(rng.integers(1, n))
            cand[rk, rt] = np.uint8((int(cand[rk, rt]) + int(rng.integers(1, 4))) & 3)
        state.cur_seqs[idx_w] = cand
        state.rep_target_m[idx_w] = next_target
    return state
