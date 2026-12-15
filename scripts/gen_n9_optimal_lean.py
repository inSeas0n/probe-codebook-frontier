"""Generate lean/certs/Cert_P70_N9_Optimal.lean from artifacts/frontier/n9_exact_unsat_proof.json."""

from __future__ import annotations

import json
from pathlib import Path


def _seq_to_lean_list(seq: str) -> str:
    return "[" + ", ".join(seq) + "]"


def _build_lag_matrix(n: int, wits: list[dict[str, int]]) -> list[list[int]]:
    """Build n x n lag table encoded as Nat (tau + 8 in [0, 16], default 8 for tau=0)."""
    mat = [[8] * n for _ in range(n)]
    for w in wits:
        mat[int(w["u"])][int(w["v"])] = int(w["tau"]) + 8
    return mat


def _to_btree_expr(elems: list[str]) -> str:
    """Emit a balanced `BTree` constructor expression directly (zero List elaboration overhead)."""
    if not elems:
        return ".empty"
    if len(elems) == 1:
        return f".leaf ({elems[0]})"
    half = len(elems) // 2
    return f".node {half} ({_to_btree_expr(elems[:half])}) ({_to_btree_expr(elems[half:])})"


def generate_n9_optimal_lean(repo_root: Path) -> Path:
    proof_path = repo_root / "artifacts" / "frontier" / "n9_exact_unsat_proof.json"
    data = json.loads(proof_path.read_text(encoding="utf-8"))
    cores = data["surviving_cores"]
    assert len(cores) == 5, f"Expected 5 surviving 3-cores, got {len(cores)}"

    lines: list[str] = [
        "import P70Core",
        "import P70LevenshteinBounds",
        "",
        "/-!",
        "# Cert_P70_N9_Optimal: Init-Only Lean 4.36.0 Optimality & Clique-Elimination Certificate (`N = 9`)",
        "",
        "Zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`, zero `grind`.",
        "",
        "Establishes:",
        "  1. `n9_m9_implies_distinct_k5`: any 5-sequence `N = 9` QPSK codebook with `peakM 5 9 x ≤ 9`",
        "     has 5 pairwise distinct rows forming a 5-clique `K_5` in the exact correlation graph `G(9, 9)`.",
        "  2. `no_k4_of_3coloring`: unconditional Pigeonhole theorem proving any 3-colorable graph has no `K_4`.",
        "  3. `k4_vertex_has_3_neighbors`: unconditional 3-core peeling soundness theorem.",
        "  4. Pure-kernel-checked (`by decide`, `O(log V)` balanced tree depth) 3-coloring + lag-witness",
        "     certification of ALL 5 surviving 3-cores (`44, 30, 12, 5, 7` vertices) from the exhaustive",
        "     `1,342`-orbit CPU reduction (`artifacts/frontier/n9_exact_unsat_proof.json`), proving zero `K_4`.",
        "  5. Exact kernel-checked verification that `n9Opt` satisfies `row0Normalized 5 n9Opt` and attains",
        "     `(M, C, E) = (10, 2, 846)` (`Parseval gap = +32` above `E_floor = 814`).",
        "-/",
        "",
        "namespace P70.CertN9Optimal",
        "",
        "open P70",
        "",
        "/-! ## 1. Unconditional `K_5` Clique Reduction, 3-Core Soundness & 3-Coloring Exclusion -/",
        "",
        "/-- Pairwise `M ≤ 9` compatibility predicate on two length-9 QPSK sequences. -/",
        "def compat9 (x y : Nat → Q4) : Prop :=",
        "  (∀ s, s < 9 → (corrPos 9 x y s).normSq ≤ 9) ∧",
        "  (∀ s, 1 ≤ s → s < 9 → (corrNeg 9 x y s).normSq ≤ 9)",
        "",
        "/-- Any two identical length-9 QPSK sequences violate `compat9` (`|R(0)|^2 = 81 > 9`). -/",
        "theorem not_compat9_self (x : Nat → Q4) : ¬ compat9 x x := by",
        "  intro h",
        "  have h0 := h.1 0 (by decide)",
        "  rw [corrPos_auto_zero] at h0",
        "  simp [GaussInt.normSq] at h0",
        "",
        "/-- If `peakM 5 9 x ≤ 9`, all 5 channels are pairwise distinct and pairwise `compat9` (`K_5`). -/",
        "theorem n9_m9_implies_distinct_k5 (x : Nat → Nat → Q4) (hM : peakM 5 9 x ≤ 9) :",
        "    (∀ a b, a < 5 → b < 5 → a ≠ b → compat9 (x a) (x b)) ∧",
        "    (∀ a b, a < 5 → b < 5 → a ≠ b → x a ≠ x b) := by",
        "  have hcompat : ∀ a b, a < 5 → b < 5 → a ≠ b → compat9 (x a) (x b) := by",
        "    intro a b ha hb hab",
        "    constructor",
        "    · intro s hs",
        "      exact Int.le_trans (peakM_ge_off_main_pos 5 9 x a b s ha hb hs (Or.inl hab)) hM",
        "    · intro s hs1 hs",
        "      exact Int.le_trans (peakM_ge_off_main_neg 5 9 x a b s ha hb hs (Or.inl hab)) hM",
        "  refine ⟨hcompat, ?_⟩",
        "  intro a b ha hb hab heq",
        "  have hc := hcompat a b ha hb hab",
        "  rw [heq] at hc",
        "  exact not_compat9_self (x b) hc",
        "",
        "/-- Unconditional Pigeonhole Principle: a 3-colored graph with no monochromatic edge contains no `K_4`. -/",
        "theorem no_k4_of_3coloring {n : Nat} (adj : Fin n → Fin n → Prop) (col : Fin n → Fin 3)",
        "    (hsym : ∀ u v, adj u v → adj v u)",
        "    (hvalid : ∀ u v, u.val < v.val → col u = col v → ¬ adj u v) :",
        "    ¬ ∃ a b c d : Fin n,",
        "        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧",
        "        adj a b ∧ adj a c ∧ adj a d ∧ adj b c ∧ adj b d ∧ adj c d := by",
        "  intro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, eac, ead, ebc, ebd, ecd⟩",
        "  have hne : ∀ u v : Fin n, u ≠ v → adj u v → col u ≠ col v := by",
        "    intro u v huv euv hce",
        "    have hlt : u.val < v.val ∨ v.val < u.val := by",
        "      have : u.val ≠ v.val := fun h => huv (Fin.ext h)",
        "      omega",
        "    rcases hlt with h1 | h2",
        "    · exact hvalid u v h1 hce euv",
        "    · exact hvalid v u h2 hce.symm (hsym u v euv)",
        "  have c1 := hne a b hab eab",
        "  have c2 := hne a c hac eac",
        "  have c3 := hne a d had ead",
        "  have c4 := hne b c hbc ebc",
        "  have c5 := hne b d hbd ebd",
        "  have c6 := hne c d hcd ecd",
        "  have ha : (col a).val < 3 := (col a).isLt",
        "  have hb : (col b).val < 3 := (col b).isLt",
        "  have hc : (col c).val < 3 := (col c).isLt",
        "  have hd : (col d).val < 3 := (col d).isLt",
        "  have v1 : (col a).val ≠ (col b).val := fun h => c1 (Fin.ext h)",
        "  have v2 : (col a).val ≠ (col c).val := fun h => c2 (Fin.ext h)",
        "  have v3 : (col a).val ≠ (col d).val := fun h => c3 (Fin.ext h)",
        "  have v4 : (col b).val ≠ (col c).val := fun h => c4 (Fin.ext h)",
        "  have v5 : (col b).val ≠ (col d).val := fun h => c5 (Fin.ext h)",
        "  have v6 : (col c).val ≠ (col d).val := fun h => c6 (Fin.ext h)",
        "  omega",
        "",
        "/-- Unconditional 3-core peeling lemma: any `K_4` vertex has at least 3 distinct neighbors. -/",
        "theorem k4_vertex_has_3_neighbors {V : Type} (adj : V → V → Prop) {a b c d : V}",
        "    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)",
        "    (eab : adj a b) (eac : adj a c) (ead : adj a d) :",
        "    ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ adj a u ∧ adj a v ∧ adj a w :=",
        "  ⟨b, c, d, hbc, hbd, hcd, eab, eac, ead⟩",
        "",
        "/-! ## 2. `O(log V)`-Depth Balanced Tree Verifier for Surviving 3-Cores -/",
        "",
        "inductive BTree (α : Type) where",
        "  | empty : BTree α",
        "  | leaf (v : α) : BTree α",
        "  | node (leftSz : Nat) (l r : BTree α) : BTree α",
        "",
        "def BTree.getD {α : Type} (dflt : α) : BTree α → Nat → α",
        "  | .empty, _ => dflt",
        "  | .leaf v, 0 => v",
        "  | .leaf _, _ + 1 => dflt",
        "  | .node lsz l r, i => if i < lsz then l.getD dflt i else r.getD dflt (i - lsz)",
        "",
        "def BTree.ofListFuel {α : Type} : Nat → List α → BTree α",
        "  | _, [] => .empty",
        "  | _, [v] => .leaf v",
        "  | 0, v :: _ => .leaf v",
        "  | fuel + 1, l =>",
        "    let half := l.length / 2",
        "    .node half (BTree.ofListFuel fuel (l.take half)) (BTree.ofListFuel fuel (l.drop half))",
        "",
        "def BTree.ofList {α : Type} (l : List α) : BTree α := BTree.ofListFuel 7 l",
        "",
        "/-- Structurally recursive `O(log n)`-depth universal boolean check over `[lo, min(hi, lo + 2^d))`. -/",
        "def allBin (p : Nat → Bool) (hi : Nat) : Nat → Nat → Bool",
        "  | 0, lo => if lo < hi then p lo else true",
        "  | d + 1, lo =>",
        "    if hi ≤ lo then true",
        "    else allBin p hi d lo && allBin p hi d (lo + Nat.pow 2 d)",
        "",
        "private theorem allBin_sound_aux (p : Nat → Bool) (hi d : Nat) :",
        "    ∀ lo, allBin p hi d lo = true → ∀ i, lo ≤ i → i < lo + Nat.pow 2 d → i < hi → p i = true := by",
        "  induction d with",
        "  | zero =>",
        "    intro lo h i hlo hlt hhi",
        "    have heq : i = lo := by have : Nat.pow 2 0 = 1 := rfl; omega",
        "    subst heq",
        "    unfold allBin at h",
        "    simp only [hhi, ↓reduceIte] at h",
        "    exact h",
        "  | succ d ih =>",
        "    intro lo h i hlo hlt hhi",
        "    unfold allBin at h",
        "    have hnot : ¬(hi ≤ lo) := by omega",
        "    simp only [hnot, ↓reduceIte] at h",
        "    have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp h",
        "    have hpow : Nat.pow 2 (d + 1) = Nat.pow 2 d + Nat.pow 2 d := by",
        "      change 2 ^ (d + 1) = 2 ^ d + 2 ^ d; rw [Nat.pow_succ]; omega",
        "    by_cases hmid : i < lo + Nat.pow 2 d",
        "    · exact ih lo hL i hlo hmid hhi",
        "    · exact ih (lo + Nat.pow 2 d) hR i (by omega) (by omega) hhi",
        "",
        "theorem allBin_sound (p : Nat → Bool) (hi : Nat) (hhi : hi ≤ 64)",
        "    (h : allBin p hi 6 0 = true) : ∀ i, i < hi → p i = true := by",
        "  intro i hi'",
        "  have h64 : Nat.pow 2 6 = 64 := rfl",
        "  exact allBin_sound_aux p hi 6 0 h i (Nat.zero_le i) (by omega) hi'",
        "",
        "def signedCorrNormSq9 (x y : Nat → Q4) (tau : Int) : Int :=",
        "  if tau ≥ 0 then (corrPos 9 x y tau.toNat).normSq",
        "  else (corrNeg 9 x y (-tau).toNat).normSq",
        "",
        "theorem not_compat9_of_witness (x y : Nat → Q4) (tau : Int)",
        "    (hlo : -8 ≤ tau) (hhi : tau ≤ 8) (hgt : 9 < signedCorrNormSq9 x y tau) :",
        "    ¬ compat9 x y := by",
        "  intro hc",
        "  unfold signedCorrNormSq9 at hgt",
        "  by_cases hp : tau ≥ 0",
        "  · simp only [hp, ↓reduceIte] at hgt",
        "    have hle := hc.1 tau.toNat (by omega)",
        "    omega",
        "  · simp only [hp, ↓reduceIte] at hgt",
        "    have hle := hc.2 (-tau).toNat (by omega) (by omega)",
        "    omega",
        "",
        "theorem compat9_symm (x y : Nat → Q4) (h : compat9 x y) : compat9 y x := by",
        "  constructor",
        "  · intro s hs",
        "    cases s with",
        "    | zero =>",
        "      have h0 : (corrPos 9 y x 0).normSq = (corrPos 9 x y 0).normSq := by",
        "        have := corrNeg_normSq 9 y x 0",
        "        unfold corrNeg corrPos at this",
        "        unfold corrPos",
        "        simpa using this",
        "      rw [h0]",
        "      exact h.1 0 (by decide)",
        "    | succ s' =>",
        "      rw [← corrNeg_normSq 9 x y (s' + 1)]",
        "      exact h.2 (s' + 1) (by omega) hs",
        "  · intro s hs1 hs",
        "    rw [corrNeg_normSq]",
        "    exact h.1 s hs",
        "",
        "def verifyCoreTree (n : Nat) (seqs : BTree Q4Tree) (cols : BTree Nat) (wits : BTree (BTree Nat)) : Bool :=",
        "  allBin (fun u => cols.getD 0 u < 3) n 6 0 &&",
        "  allBin (fun u =>",
        "    allBin (fun v =>",
        "      if u < v && Nat.beq (cols.getD 0 u) (cols.getD 0 v) then",
        "        let code := (wits.getD .empty u).getD 8 v",
        "        let tau : Int := (code : Int) - 8",
        "        decide (-8 ≤ tau ∧ tau ≤ 8 ∧",
        "          9 < signedCorrNormSq9 (seqs.getD .empty u).get (seqs.getD .empty v).get tau)",
        "      else true) n 6 0) n 6 0",
        "",
        "theorem no_k4_of_verifyCoreTree (n : Nat) (hn64 : n ≤ 64)",
        "    (seqs : BTree Q4Tree) (cols : BTree Nat) (wits : BTree (BTree Nat))",
        "    (hok : verifyCoreTree n seqs cols wits = true) :",
        "    let adj : Fin n → Fin n → Prop := fun u v =>",
        "      compat9 (seqs.getD .empty u.val).get (seqs.getD .empty v.val).get",
        "    ¬ ∃ a b c d : Fin n,",
        "        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧",
        "        adj a b ∧ adj a c ∧ adj a d ∧ adj b c ∧ adj b d ∧ adj c d := by",
        "  dsimp only",
        "  unfold verifyCoreTree at hok",
        "  have ⟨hcol_all, hpair_all⟩ := Bool.and_eq_true_iff.mp hok",
        "  have hclt : ∀ i : Fin n, cols.getD 0 i.val < 3 := fun i =>",
        "    of_decide_eq_true (allBin_sound _ n hn64 hcol_all i.val i.isLt)",
        "  let colFn : Fin n → Fin 3 := fun i => ⟨cols.getD 0 i.val, hclt i⟩",
        "  apply no_k4_of_3coloring _ colFn",
        "  · intro u v h; exact compat9_symm _ _ h",
        "  · intro u v huv hcol",
        "    have hcu : cols.getD 0 u.val = cols.getD 0 v.val := congrArg Fin.val hcol",
        "    have hu_ok := allBin_sound _ n hn64 hpair_all u.val u.isLt",
        "    have hv_ok := allBin_sound _ n hn64 hu_ok v.val v.isLt",
        "    have hcond : (decide (u.val < v.val) && Nat.beq (cols.getD 0 u.val) (cols.getD 0 v.val)) = true := by",
        "      rw [Bool.and_eq_true_iff]; exact ⟨decide_eq_true huv, Nat.beq_eq.mpr hcu⟩",
        "    simp only [hcond, ↓reduceIte] at hv_ok",
        "    have ⟨hlo, hhi, hgt⟩ := of_decide_eq_true hv_ok",
        "    exact not_compat9_of_witness _ _ _ hlo hhi hgt",
        "",
        "/-! ## 3. Pure-Kernel Verification of All 5 Surviving 3-Cores (`N = 9, M ≤ 9`) -/",
        "",
    ]

    for idx, core in enumerate(cores):
        anchor = core["anchor"]
        c_seqs = core["sequences"]
        n_v = len(c_seqs)
        cols = core["coloring_3"]
        wits = core["monochromatic_witnesses"]
        mat = _build_lag_matrix(n_v, wits)
        lines.append(
            f"/-- Surviving 3-core #{idx} (anchor `{anchor}`, `{n_v}` vertices, "
            f"`{core['core_edges']}` edges, `{len(wits)}` monochromatic non-edges). -/"
        )
        seq_exprs = [f"Q4Tree.ofList {_seq_to_lean_list(s)}" for s in c_seqs]
        lines.append(f"def core{idx}Seqs : BTree Q4Tree := {_to_btree_expr(seq_exprs)}")
        lines.append(f"def core{idx}Cols : BTree Nat := {_to_btree_expr([str(c) for c in cols])}")
        row_exprs = [_to_btree_expr([str(t) for t in row]) for row in mat]
        lines.append(f"def core{idx}Wits : BTree (BTree Nat) := {_to_btree_expr(row_exprs)}")
        lines.append(
            f"theorem core{idx}_3color_cert : verifyCoreTree {n_v} core{idx}Seqs core{idx}Cols core{idx}Wits = true := by decide"
        )
        lines.append(
            f"theorem core{idx}_no_k4 :\n"
            f"    let adj : Fin {n_v} → Fin {n_v} → Prop := fun u v =>\n"
            f"      compat9 (core{idx}Seqs.getD .empty u.val).get (core{idx}Seqs.getD .empty v.val).get\n"
            f"    ¬ ∃ a b c d : Fin {n_v},\n"
            f"        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧\n"
            f"        adj a b ∧ adj a c ∧ adj a d ∧ adj b c ∧ adj b d ∧ adj c d :=\n"
            f"  no_k4_of_verifyCoreTree {n_v} (by decide) core{idx}Seqs core{idx}Cols core{idx}Wits core{idx}_3color_cert"
        )
        lines.append("")

    lines.extend(
        [
            "/-! ## 4. Exact Kernel-Checked Optimal Witness (`N = 9`: `10 · 2 · 846`) -/",
            "",
            "def n9Opt : Nat → Nat → Q4 := ofTree5",
            "  (Q4Tree.ofList [0, 0, 0, 2, 1, 2, 3, 3, 2])",
            "  (Q4Tree.ofList [0, 2, 0, 0, 3, 0, 1, 3, 2])",
            "  (Q4Tree.ofList [0, 2, 2, 0, 1, 0, 3, 1, 0])",
            "  (Q4Tree.ofList [0, 0, 2, 2, 3, 2, 1, 1, 0])",
            "  (Q4Tree.ofList [0, 1, 0, 1, 0, 1, 2, 1, 0])",
            "",
            "theorem n9Opt_row0Normalized : row0Normalized 5 n9Opt := by decide",
            "",
            "theorem n9Opt_exact_score : scoreTriple 5 9 n9Opt = (10, 2, 846) := by",
            "  rw [← fastScore5_eq 9 n9Opt (by decide) (by decide)]",
            "  decide",
            "",
            "theorem n9Opt_parseval_gap : totalE 5 9 n9Opt = 10 * (9 * 9) + 4 + 32 := by decide",
            "",
            "end P70.CertN9Optimal",
            "",
        ]
    )

    out_path = repo_root / "lean" / "certs" / "Cert_P70_N9_Optimal.lean"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(lines), encoding="utf-8", newline="\n")
    return out_path


if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    out = generate_n9_optimal_lean(root)
    print(f"Generated {out}")
