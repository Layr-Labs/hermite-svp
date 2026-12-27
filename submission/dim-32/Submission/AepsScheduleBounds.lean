import Submission.EuclidGS
import Submission.AepsBounds
import Submission.BlockLLLDefs

/-!
# Concrete `dim-33` Schedule Bounds (`gsSqQ` Non-Compounding + Euclid Chains + Cycle Caps)

Pure-math companion to `AepsBounds.lean`, `EuclidGS.lean`, `BlockLLL.lean`, and `DualTableAsm.lean`
(zero edits to `LLLBounds.lean`):

1. `gsSqQ_last_le_max_rowSqQ`: for ANY unimodular change of basis `B0 = rowTr B' V` (`V.det ≠ 0`),
   the last Gram–Schmidt squared norm satisfies `gsSqQ B' (k - 1) ≤ max_r rowSqQ B0 r`.
2. `rowSqQ_le_2p108_of_entry_bound`: `rowSqQ B' r ≤ 2 ^ 108` for `k ≤ 33` and entry cap `M ≤ 2 ^ 51`.
3. `primal_euclid_gsSqQ_le`: **exact 0-bit-growth** proof that `IsPrimalEuclidChain` preserves
   `∀ t < k, gsSqQ B t ≤ M_gs` whenever `primalSqNormQ B0 a c x ≤ M_gs` (no Lovász needed!).
4. `dual_euclid_gsSqQ_le` & `dual_euclid_gsSqQ_23_33_le`: exact per-index `gsSqQ` bounds across
   `IsDualEuclidChain`, specializing for `DualEuclidInsert(23, 33)` on LLL-reduced `B0`
   (`gsSqQ ≤ 33 * 2^50`) to `gsSqQ B' t ≤ 2 ^ 59` for all `t < 33`, plus exact product bounds
   `∏_{t < m} gsSqQ B' t ≤ 2 ^ 1723` (`m ≤ 31`) and `≤ 2 ^ 1778` (`m = 32`).
5. `gsMuQ_rowTr_lt_le`: direct `|gsMuQ (rowTr B0 U) i l| ≤ (1 / 2) * ∑ t, |U t i|` for `l < a`
   under `IsWindowUnimodular k a c U` when `|gsMuQ B0 t l| ≤ 1 / 2`.
6. Concrete `Nat` cycle-cap proofs for `cBlllBareiss`, `cSrRow`, `cBlockLLL` (`k ≤ 33, L = 30`),
   and `cDualTable` (`d ≤ 16, L = 30`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.AepsScheduleBounds

open HermiteSVP.Gen HermiteSVP.DualBareiss HermiteSVP.DualBlockNorm
open HermiteSVP.Compose HermiteSVP.EuclidInsert HermiteSVP.EuclidBridge HermiteSVP.EuclidGS
open HermiteSVP.AepsBounds

private theorem prod_le_prod_q {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga ih' hfs (le_trans hfa hga)

private theorem one_le_prod_q {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod_q s (fun _ => 1) f (fun _ _ => zero_le_one) hf

private theorem rowTr_one_eq {k : ℕ} (B : Fin k → Fin k → ℤ) : rowTr B 1 = B := by
  funext r col
  simp only [rowTr, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem rowTr_mul_eq {k : ℕ} (B : Fin k → Fin k → ℤ)
    (U1 U2 : Matrix (Fin k) (Fin k) ℤ) :
    rowTr (rowTr B U1) U2 = rowTr B (U1 * U2) := by
  funext r col
  simp only [rowTr, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by ring

private theorem bStar_eq_of_prefix_eq {k p : ℕ} (B0 B1 : Fin k → Fin k → ℤ)
    (hp : p ≤ k)
    (hpre : ∀ i (hi : i < p), B1 ⟨i, by omega⟩ = B0 ⟨i, by omega⟩) :
    ∀ l (hl : l < p), bStar B1 l (by omega) = bStar B0 l (by omega) := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hlp
    funext r
    rw [bStar, bStar]
    have hrow : ∀ cc : Fin k, (B1 ⟨l, by omega⟩ cc : ℚ) = (B0 ⟨l, by omega⟩ cc : ℚ) :=
      fun cc => by rw [hpre l hlp]
    have hih : ∀ j : Fin l, bStar B1 j.val (by omega) = bStar B0 j.val (by omega) :=
      fun j => ih j.val j.isLt (lt_trans j.isLt hlp)
    simp only [hrow, hih]

section LastGSBound

variable {k : ℕ}

/-- Non-compounding lattice invariant: if `B0 = rowTr B' V` with `V.det ≠ 0` (in particular,
for any unimodular change of basis between `B0` and `B'`), then the last Gram–Schmidt vector
of `B'` satisfies `gsSqQ B' (k - 1) ≤ max_r rowSqQ B0 r`. -/
theorem gsSqQ_last_le_max_rowSqQ (B0 B' : Fin k → Fin k → ℤ)
    (hk : 0 < k) (hdet' : (Matrix.of B').det ≠ 0)
    (V : Matrix (Fin k) (Fin k) ℤ) (hV : V.det ≠ 0)
    (hB0 : B0 = rowTr B' V)
    {M : ℚ} (hM : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ M) :
    gsSqQ B' (k - 1) (by omega) ≤ M := by
  have hk1 : k - 1 < k := by omega
  have hcol_nz : ∃ r : Fin k, V ⟨k - 1, hk1⟩ r ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hdet0 : V.det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero ⟨k - 1, hk1⟩ (fun r => hall r)
    exact hV hdet0
  obtain ⟨r, hr_nz⟩ := hcol_nz
  have hdot : ∑ c : Fin k, (B0 r c : ℚ) * bStar B' (k - 1) hk1 c =
      (V ⟨k - 1, hk1⟩ r : ℚ) * gsSqQ B' (k - 1) hk1 := by
    have hrew : ∑ c : Fin k, (B0 r c : ℚ) * bStar B' (k - 1) hk1 c =
        ∑ t : Fin k, (V t r : ℚ) * (∑ c : Fin k, (B' t c : ℚ) * bStar B' (k - 1) hk1 c) := by
      calc ∑ c : Fin k, (B0 r c : ℚ) * bStar B' (k - 1) hk1 c
          = ∑ c : Fin k, (∑ t : Fin k, (V t r : ℚ) * (B' t c : ℚ)) * bStar B' (k - 1) hk1 c := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [hB0]; simp only [rowTr, Int.cast_sum, Int.cast_mul]
        _ = ∑ c : Fin k, ∑ t : Fin k, (V t r : ℚ) * ((B' t c : ℚ) * bStar B' (k - 1) hk1 c) :=
            Finset.sum_congr rfl fun c _ => by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ t : Fin k, (V t r : ℚ) * (∑ c : Fin k, (B' t c : ℚ) * bStar B' (k - 1) hk1 c) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
    rw [hrew, Finset.sum_eq_single ⟨k - 1, hk1⟩]
    · congr 1
      have hexp := fun c => row_expand B' hk1 c
      have hlin := lin_dot B' hdet' (Finset.range k) {k - 1}
        (fun l hl => Finset.mem_range.mp hl)
        (fun l hl => by simp at hl; subst hl; exact hk1)
        (fun l => uN B' l (k - 1)) (fun _ => 1)
      have hrange : Finset.range k = Finset.range (k - 1 + 1) := by congr 1; omega
      have he1 : ∑ c : Fin k, (B' ⟨k - 1, hk1⟩ c : ℚ) * bStar B' (k - 1) hk1 c =
          ∑ c : Fin k, (∑ l ∈ Finset.range k, uN B' l (k - 1) * bsN B' l c) *
            (∑ l ∈ ({k - 1} : Finset ℕ), (1 : ℚ) * bsN B' l c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hrange, hexp c, Finset.sum_singleton, one_mul, bsN_eq B' hk1 c]
      rw [he1, hlin, eval_diag]
      have hinter : Finset.range k ∩ {k - 1} = {k - 1} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · intro h; subst h; exact ⟨hk1, rfl⟩
      rw [hinter, Finset.sum_singleton]
      simp [uN, gsSqQ_eq_gsSqN B' hk1]
    · intro t _ ht
      have hlt : t.val < k - 1 := by
        have hne : t.val ≠ k - 1 := fun h => ht (Fin.ext h)
        omega
      have hexp := fun c => row_expand B' t.isLt c
      have hlin := lin_dot B' hdet' (Finset.range (t.val + 1)) {k - 1}
        (fun l hl => by have := Finset.mem_range.mp hl; omega)
        (fun l hl => by simp at hl; subst hl; exact hk1)
        (fun l => uN B' l t.val) (fun _ => 1)
      have he1 : ∑ c : Fin k, (B' t c : ℚ) * bStar B' (k - 1) hk1 c =
          ∑ c : Fin k, (∑ l ∈ Finset.range (t.val + 1), uN B' l t.val * bsN B' l c) *
            (∑ l ∈ ({k - 1} : Finset ℕ), (1 : ℚ) * bsN B' l c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hexp c, Finset.sum_singleton, one_mul, bsN_eq B' hk1 c]
      rw [he1, hlin, eval_diag]
      have hinter : Finset.range (t.val + 1) ∩ {k - 1} = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨h1, rfl⟩; omega
      rw [hinter, Finset.sum_empty, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hCS : (∑ c : Fin k, (B0 r c : ℚ) * bStar B' (k - 1) hk1 c) ^ 2 ≤
      rowSqQ B0 r.val r.isLt * gsSqQ B' (k - 1) hk1 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun c : Fin k => (B0 r c : ℚ)) (bStar B' (k - 1) hk1)
    have hsq1 : ∑ c : Fin k, (B0 r c : ℚ) ^ 2 = rowSqQ B0 r.val r.isLt := by
      rw [rowSqQ_eq_sum]
    have hsq2 : ∑ c : Fin k, (bStar B' (k - 1) hk1 c) ^ 2 = gsSqQ B' (k - 1) hk1 :=
      Finset.sum_congr rfl fun c _ => sq _
    simpa only [hsq1, hsq2] using h
  rw [hdot] at hCS
  have hgs_pos : 0 < gsSqQ B' (k - 1) hk1 := (bStar_props B' hdet' (k - 1) hk1).2.1
  have hv2 : (1 : ℚ) ≤ (V ⟨k - 1, hk1⟩ r : ℚ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ |V ⟨k - 1, hk1⟩ r| := Int.one_le_abs hr_nz
    have h2 : (1 : ℤ) ≤ V ⟨k - 1, hk1⟩ r ^ 2 := by nlinarith [sq_abs (V ⟨k - 1, hk1⟩ r)]
    exact_mod_cast h2
  have hle_row : gsSqQ B' (k - 1) hk1 ≤ rowSqQ B0 r.val r.isLt := by
    have hsq : gsSqQ B' (k - 1) hk1 ^ 2 ≤ ((V ⟨k - 1, hk1⟩ r : ℚ) * gsSqQ B' (k - 1) hk1) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (gsSqQ B' (k - 1) hk1)]
    nlinarith
  exact le_trans hle_row (hM r.val r.isLt)

end LastGSBound

section RowSqQBounds

/-- `rowSqQ B' r ≤ 2 ^ 108` from any entry bound `(B' r col).natAbs ≤ M` with `k ≤ 33` and `M ≤ 2 ^ 51`. -/
theorem rowSqQ_le_2p108_of_entry_bound {k : ℕ} (hk33 : k ≤ 33) (B' : Fin k → Fin k → ℤ)
    {M : ℕ} (hM : M ≤ 2 ^ 51)
    (hbnd : ∀ r col : Fin k, (B' r col).natAbs ≤ M)
    (r : ℕ) (hr : r < k) :
    rowSqQ B' r hr ≤ (2 : ℚ) ^ 108 := by
  have h1 := rowSqQ_le_of_entry_bound B' hr (M := M) (fun col => hbnd ⟨r, hr⟩ col)
  have hkQ : (k : ℚ) ≤ 33 := by exact_mod_cast hk33
  have hMQ : (M : ℚ) ≤ (2 : ℚ) ^ 51 := by exact_mod_cast hM
  have hM2 : (M : ℚ) ^ 2 ≤ ((2 : ℚ) ^ 51) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hMQ 2
  calc rowSqQ B' r hr ≤ (k : ℚ) * (M : ℚ) ^ 2 := h1
    _ ≤ 33 * ((2 : ℚ) ^ 51) ^ 2 := by nlinarith
    _ ≤ (2 : ℚ) ^ 108 := by norm_num

end RowSqQBounds

section PrimalEuclidGSBounds

variable {k : ℕ}

/-- Projection helper for an adjacent 2×2 primal Euclid step: if `B1 = rowTr B U1` with
`IsWindowUnimodular k (j - 1) (j + 1) U1`, `g1 * B1 (j - 1) = u * B (j - 1) + w * B j`, and `g1 ≠ 0`,
then:
- if `w ≠ 0` and `g1.natAbs ∣ w.natAbs`, then `gsSqQ B j ≤ gsSqQ B1 (j - 1)` (hence `gsSqQ B1 j ≤ gsSqQ B (j - 1)`);
- if `w = 0` and `g1.natAbs = u.natAbs`, then `gsSqQ B (j - 1) ≤ gsSqQ B1 (j - 1)` (hence `gsSqQ B1 j ≤ gsSqQ B j`). -/
private theorem primal_adj2_gsSqQ_j_le (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0)
    {j : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {U1 : Matrix (Fin k) (Fin k) ℤ} (hU1 : IsWindowUnimodular k (j - 1) (j + 1) U1)
    {u w g1 : ℤ} (hg1 : g1 ≠ 0)
    (hinv : ∀ col : Fin k,
      g1 * rowTr B U1 ⟨j - 1, by omega⟩ col =
        u * B ⟨j - 1, by omega⟩ col + w * B ⟨j, hjk⟩ col)
    (hgcd : g1.natAbs = Nat.gcd u.natAbs w.natAbs)
    {M_gs : ℚ}
    (hgs_j1 : gsSqQ B (j - 1) (by omega) ≤ M_gs)
    (hgs_j : gsSqQ B j hjk ≤ M_gs) :
    gsSqQ (rowTr B U1) j hjk ≤ M_gs := by
  let B1 := rowTr B U1
  have hdet1 : (Matrix.of B1).det ≠ 0 := det_rowTr_ne B hU1 hdet
  have hj1k : j - 1 < k := by omega
  have hg1Q : (g1 : ℚ) ≠ 0 := by exact_mod_cast hg1
  have hpre : ∀ i (hi : i < j - 1), B1 ⟨i, by omega⟩ = B ⟨i, by omega⟩ := by
    intro i hi
    funext col
    simp only [B1, rowTr]
    rw [Finset.sum_eq_single ⟨i, by omega⟩]
    · have h1 := hU1.id_outside ⟨i, by omega⟩ (by dsimp; omega) ⟨i, by omega⟩
      simp at h1; rw [h1, one_mul]
    · intro t _ ht
      have h1 := hU1.id_outside ⟨i, by omega⟩ (by dsimp; omega) t
      rw [if_neg ht] at h1; rw [h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbStar_pre : ∀ l (hl : l < j - 1), bStar B1 l (by omega) = bStar B l (by omega) :=
    bStar_eq_of_prefix_eq B B1 (by omega) hpre
  have hU1' : IsWindowUnimodular k (j - 1) ((j - 1) + 2) U1 := by
    rwa [show (j - 1) + 2 = j + 1 by omega]
  have hmul_raw := gsSqQ_rowTr_adj2_mul B hdet (j := j - 1) (by omega) hU1'
  have hmul : gsSqQ B1 (j - 1) hj1k * gsSqQ B1 j hjk = gsSqQ B (j - 1) hj1k * gsSqQ B j hjk := by
    simpa only [B1, show (j - 1) + 1 = j by omega] using hmul_raw
  have hpos_B1_j1 : 0 < gsSqQ B1 (j - 1) hj1k := (bStar_props B1 hdet1 (j - 1) hj1k).2.1
  have hpos_B_j1 : 0 < gsSqQ B (j - 1) hj1k := (bStar_props B hdet (j - 1) hj1k).2.1
  have hpos_B_j : 0 < gsSqQ B j hjk := (bStar_props B hdet j hjk).2.1
  -- General helper: for any `p ∈ {j - 1, j}`, `gsDot (bStar B1 (j - 1)) (bStar B p) = gsDot (B1 (j - 1)) (bStar B p)`.
  have hdot_reduce : ∀ p (hp : p < k), j - 1 ≤ p →
      gsDot (bStar B1 (j - 1) hj1k) (bStar B p hp) =
        ∑ col : Fin k, (B1 ⟨j - 1, hj1k⟩ col : ℚ) * bStar B p hp col := by
    intro p hp hjp
    have hbp_eq : ∀ col : Fin k, bStar B1 (j - 1) hj1k col =
        (B1 ⟨j - 1, hj1k⟩ col : ℚ) -
          ∑ l : Fin (j - 1), gsMuQ B1 (j - 1) l.val hj1k (by omega) * bStar B1 l.val (by omega) col := by
      intro col; have := row_eq_bStar_sum B1 hj1k col; linarith
    unfold gsDot
    calc ∑ col : Fin k, bStar B1 (j - 1) hj1k col * bStar B p hp col
        = ∑ col : Fin k, ((B1 ⟨j - 1, hj1k⟩ col : ℚ) * bStar B p hp col -
            ∑ l : Fin (j - 1), gsMuQ B1 (j - 1) l.val hj1k (by omega) *
              (bStar B1 l.val (by omega) col * bStar B p hp col)) := by
          refine Finset.sum_congr rfl fun col _ => ?_
          rw [hbp_eq col, sub_mul, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun l _ => by ring
      _ = (∑ col : Fin k, (B1 ⟨j - 1, hj1k⟩ col : ℚ) * bStar B p hp col) -
            ∑ l : Fin (j - 1), gsMuQ B1 (j - 1) l.val hj1k (by omega) *
              (∑ col : Fin k, bStar B1 l.val (by omega) col * bStar B p hp col) := by
          rw [Finset.sum_sub_distrib, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ col : Fin k, (B1 ⟨j - 1, hj1k⟩ col : ℚ) * bStar B p hp col := by
          have h0 : ∑ l : Fin (j - 1), gsMuQ B1 (j - 1) l.val hj1k (by omega) *
              (∑ col : Fin k, bStar B1 l.val (by omega) col * bStar B p hp col) = 0 :=
            Finset.sum_eq_zero fun l _ => by
              have hl_eq := hbStar_pre l.val l.isLt
              have horth := (bStar_props B hdet p hp).1 l.val (by omega)
              have hcomm : ∑ col : Fin k, bStar B1 l.val (by omega) col * bStar B p hp col =
                  gsDot (bStar B p hp) (bStar B l.val (by omega)) := by
                rw [hl_eq]; unfold gsDot
                exact Finset.sum_congr rfl fun col _ => mul_comm _ _
              rw [hcomm, horth, mul_zero]
          rw [h0, sub_zero]
  -- Helper: `∑ col, B ⟨r, hr⟩ col * bStar B p hp col` for `r ≤ p`.
  have hrow_bStar : ∀ r (hr : r < k) p (hp : p < k), r ≤ p →
      ∑ col : Fin k, (B ⟨r, hr⟩ col : ℚ) * bStar B p hp col =
        if r = p then gsSqQ B p hp else 0 := by
    intro r hr p hp hrp
    have hexp := fun col => row_expand B hr col
    have hlin := lin_dot B hdet (Finset.range (r + 1)) {p}
      (fun l hl => by have := Finset.mem_range.mp hl; omega)
      (fun l hl => by simp at hl; subst hl; exact hp)
      (fun l => uN B l r) (fun _ => 1)
    have he1 : ∑ col : Fin k, (B ⟨r, hr⟩ col : ℚ) * bStar B p hp col =
        ∑ col : Fin k, (∑ l ∈ Finset.range (r + 1), uN B l r * bsN B l col) *
          (∑ l ∈ ({p} : Finset ℕ), (1 : ℚ) * bsN B l col) := by
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [hexp col, Finset.sum_singleton, one_mul, bsN_eq B hp col]
    rw [he1, hlin, eval_diag]
    by_cases heq : r = p
    · rw [if_pos heq]
      have hinter : Finset.range (r + 1) ∩ {p} = {p} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · intro h; subst h; exact ⟨by omega, rfl⟩
      rw [hinter, Finset.sum_singleton]
      simp [uN, heq, gsSqQ_eq_gsSqN B hp]
    · rw [if_neg heq]
      have hinter : Finset.range (r + 1) ∩ {p} = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨h1, rfl⟩; omega
      rw [hinter, Finset.sum_empty]
  have hB1_row : ∀ col : Fin k, (B1 ⟨j - 1, hj1k⟩ col : ℚ) =
      ((u : ℚ) / g1) * (B ⟨j - 1, hj1k⟩ col : ℚ) + ((w : ℚ) / g1) * (B ⟨j, hjk⟩ col : ℚ) := by
    intro col
    have h1 : (g1 : ℚ) * (B1 ⟨j - 1, hj1k⟩ col : ℚ) =
        (u : ℚ) * (B ⟨j - 1, hj1k⟩ col : ℚ) + (w : ℚ) * (B ⟨j, hjk⟩ col : ℚ) := by
      exact_mod_cast hinv col
    have h2 : (B1 ⟨j - 1, hj1k⟩ col : ℚ) =
        ((u : ℚ) * (B ⟨j - 1, hj1k⟩ col : ℚ) + (w : ℚ) * (B ⟨j, hjk⟩ col : ℚ)) / g1 :=
      eq_div_of_mul_eq hg1Q (by linarith)
    rw [h2]; ring
  by_cases hw0 : w = 0
  · -- `w = 0`: `|g1| = |u|`, so `gsDot (bStar B1 (j - 1)) (bStar B (j - 1)) = (u / g1) * gsSqQ B (j - 1)`.
    have hdot : gsDot (bStar B1 (j - 1) hj1k) (bStar B (j - 1) hj1k) =
        ((u : ℚ) / g1) * gsSqQ B (j - 1) hj1k := by
      rw [hdot_reduce (j - 1) hj1k (le_refl _)]
      have hrew : ∑ col : Fin k, (B1 ⟨j - 1, hj1k⟩ col : ℚ) * bStar B (j - 1) hj1k col =
          ((u : ℚ) / g1) * ∑ col : Fin k, (B ⟨j - 1, hj1k⟩ col : ℚ) * bStar B (j - 1) hj1k col := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun col _ => ?_
        rw [hB1_row col, hw0]; simp; ring
      rw [hrew, hrow_bStar (j - 1) hj1k (j - 1) hj1k (le_refl _), if_pos rfl]
    have hCS : (gsDot (bStar B1 (j - 1) hj1k) (bStar B (j - 1) hj1k)) ^ 2 ≤
        gsSqQ B1 (j - 1) hj1k * gsSqQ B (j - 1) hj1k := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (bStar B1 (j - 1) hj1k) (bStar B (j - 1) hj1k)
      have h1 : ∑ col : Fin k, (bStar B1 (j - 1) hj1k col) ^ 2 = gsSqQ B1 (j - 1) hj1k :=
        Finset.sum_congr rfl fun col _ => sq _
      have h2 : ∑ col : Fin k, (bStar B (j - 1) hj1k col) ^ 2 = gsSqQ B (j - 1) hj1k :=
        Finset.sum_congr rfl fun col _ => sq _
      simpa only [gsDot, h1, h2] using h
    rw [hdot] at hCS
    have hratio : ((u : ℚ) / g1) ^ 2 = 1 := by
      have hna : g1.natAbs = u.natAbs := by rw [hgcd, hw0]; simp
      have hsqZ : (u : ℚ) ^ 2 = (g1 : ℚ) ^ 2 := by
        have h1 : (u : ℤ) ^ 2 = (g1 : ℤ) ^ 2 := by
          rw [← Int.natAbs_sq u, ← Int.natAbs_sq g1, hna]
        exact_mod_cast h1
      rw [div_pow, hsqZ, div_self (pow_ne_zero 2 hg1Q)]
    have hle : gsSqQ B (j - 1) hj1k ≤ gsSqQ B1 (j - 1) hj1k := by
      rw [mul_pow, hratio, one_mul] at hCS
      nlinarith
    have hBj_le : gsSqQ B1 j hjk ≤ gsSqQ B j hjk := by nlinarith
    exact le_trans hBj_le hgs_j
  · -- `w ≠ 0`: `g1.natAbs ∣ w.natAbs`, so `|w / g1| ≥ 1`, hence `gsSqQ B j ≤ gsSqQ B1 (j - 1)`.
    have hdot : gsDot (bStar B1 (j - 1) hj1k) (bStar B j hjk) =
        ((w : ℚ) / g1) * gsSqQ B j hjk := by
      rw [hdot_reduce j hjk (by omega)]
      have hrew : ∑ col : Fin k, (B1 ⟨j - 1, hj1k⟩ col : ℚ) * bStar B j hjk col =
          ((u : ℚ) / g1) * (∑ col : Fin k, (B ⟨j - 1, hj1k⟩ col : ℚ) * bStar B j hjk col) +
          ((w : ℚ) / g1) * (∑ col : Fin k, (B ⟨j, hjk⟩ col : ℚ) * bStar B j hjk col) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun col _ => ?_
        rw [hB1_row col]; ring
      rw [hrew, hrow_bStar (j - 1) hj1k j hjk (by omega), if_neg (by omega),
          hrow_bStar j hjk j hjk (le_refl _), if_pos rfl, mul_zero, zero_add]
    have hCS : (gsDot (bStar B1 (j - 1) hj1k) (bStar B j hjk)) ^ 2 ≤
        gsSqQ B1 (j - 1) hj1k * gsSqQ B j hjk := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (bStar B1 (j - 1) hj1k) (bStar B j hjk)
      have h1 : ∑ col : Fin k, (bStar B1 (j - 1) hj1k col) ^ 2 = gsSqQ B1 (j - 1) hj1k :=
        Finset.sum_congr rfl fun col _ => sq _
      have h2 : ∑ col : Fin k, (bStar B j hjk col) ^ 2 = gsSqQ B j hjk :=
        Finset.sum_congr rfl fun col _ => sq _
      simpa only [gsDot, h1, h2] using h
    rw [hdot] at hCS
    have hratio : (1 : ℚ) ≤ ((w : ℚ) / g1) ^ 2 := by
      have hdvd : g1.natAbs ∣ w.natAbs := by rw [hgcd]; exact Nat.gcd_dvd_right _ _
      have hw_pos : 0 < w.natAbs := Int.natAbs_pos.mpr hw0
      have hleN : g1.natAbs ≤ w.natAbs := Nat.le_of_dvd hw_pos hdvd
      have hsqZ : (g1 : ℚ) ^ 2 ≤ (w : ℚ) ^ 2 := by
        have h1 : (g1 : ℤ) ^ 2 ≤ (w : ℤ) ^ 2 := by
          rw [← Int.natAbs_sq g1, ← Int.natAbs_sq w]
          exact_mod_cast Nat.pow_le_pow_left hleN 2
        exact_mod_cast h1
      rw [div_pow, one_le_div (by positivity)]
      exact hsqZ
    have hle : gsSqQ B j hjk ≤ gsSqQ B1 (j - 1) hj1k := by
      rw [mul_pow] at hCS
      have hsq_le : gsSqQ B j hjk ^ 2 ≤ ((w : ℚ) / g1) ^ 2 * gsSqQ B j hjk ^ 2 := by
        nlinarith [sq_nonneg (gsSqQ B j hjk)]
      nlinarith
    have hBj_le : gsSqQ B1 j hjk ≤ gsSqQ B (j - 1) hj1k := by nlinarith
    exact le_trans hBj_le hgs_j1

set_option maxHeartbeats 400000 in
private theorem primal_euclid_chain_gsSqQ_le_aux {a c j : ℕ}
    (B_init B B' : Fin k → Fin k → ℤ) (x_init x : ℕ → ℤ)
    (hdet0 : (Matrix.of B_init).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0)
    (haj : a ≤ j) (hjc : j < c) (hck : c ≤ k)
    (hpre : ∀ i (hi : i < j), B ⟨i, by omega⟩ = B_init ⟨i, by omega⟩)
    (hx_pre : ∀ t, a ≤ t → t < j → x t = x_init t)
    (hcombo : ∀ col : Fin k, (x j : ℚ) * (B ⟨j, by omega⟩ col : ℚ) =
      ∑ t ∈ Finset.Ico j c, if h : t < k then (x_init t : ℚ) * (B_init ⟨t, h⟩ col : ℚ) else 0)
    {M_gs : ℚ}
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs)
    (hpr : primalSqNormQ B_init a c x_init ≤ M_gs)
    (hc : IsPrimalEuclidChain k a j B B' x) :
    ∀ t (ht : t < k), gsSqQ B' t ht ≤ M_gs := by
  induction hc with
  | base _ _ => exact hgs
  | @step j' haj' hj'k B0 Bf x0 x1 U1 hU1 g1 hinv hgcd hg0 hx1_eq hx1_oth hrest ih =>
    let B1 := rowTr B0 U1
    have hdet1 : (Matrix.of B1).det ≠ 0 := det_rowTr_ne B0 hU1 hdet
    have hpre1 : ∀ i (hi : i < j' - 1), B1 ⟨i, by omega⟩ = B_init ⟨i, by omega⟩ := by
      intro i hi
      have hB1 : B1 ⟨i, by omega⟩ = B0 ⟨i, by omega⟩ := by
        funext col
        simp only [B1, rowTr]
        rw [Finset.sum_eq_single ⟨i, by omega⟩]
        · have h1 := hU1.id_outside ⟨i, by omega⟩ (by dsimp; omega) ⟨i, by omega⟩
          simp at h1; rw [h1, one_mul]
        · intro t _ ht
          have h1 := hU1.id_outside ⟨i, by omega⟩ (by dsimp; omega) t
          rw [if_neg ht] at h1; rw [h1, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hB1.trans (hpre i (by omega))
    have hx1_pre : ∀ t, a ≤ t → t < j' - 1 → x1 t = x_init t := by
      intro t ht1 ht2
      rw [hx1_oth t ht1 ht2]
      exact hx_pre t ht1 (by omega)
    have hcombo1 : ∀ col : Fin k, (x1 (j' - 1) : ℚ) * (B1 ⟨j' - 1, by omega⟩ col : ℚ) =
        ∑ t ∈ Finset.Ico (j' - 1) c,
          if h : t < k then (x_init t : ℚ) * (B_init ⟨t, h⟩ col : ℚ) else 0 := by
      intro col
      rw [hx1_eq]
      have h1 : (g1 : ℚ) * (B1 ⟨j' - 1, by omega⟩ col : ℚ) =
          (x0 (j' - 1) : ℚ) * (B0 ⟨j' - 1, by omega⟩ col : ℚ) +
          (x0 j' : ℚ) * (B0 ⟨j', hj'k⟩ col : ℚ) := by
        exact_mod_cast hinv col
      rw [h1, hx_pre (j' - 1) (by omega) (by omega), hpre (j' - 1) (by omega), hcombo col]
      have hj_eq : j' - 1 + 1 = j' := by omega
      have hsplit := Finset.sum_eq_sum_Ico_succ_bot (a := j' - 1) (b := c) (by omega)
        (f := fun t => if h : t < k then (x_init t : ℚ) * (B_init ⟨t, h⟩ col : ℚ) else 0)
      rw [hsplit, hj_eq, dif_pos (by omega)]
    have hgs1 : ∀ t (ht : t < k), gsSqQ B1 t ht ≤ M_gs := by
      intro t ht
      by_cases hlt : t < j' - 1
      · rw [gsSqQ_rowTr_outside_lt B0 hU1 ht hlt]; exact hgs t ht
      · by_cases hge : j' + 1 ≤ t
        · rw [gsSqQ_rowTr_outside_ge B0 hdet hU1 ht hge]; exact hgs t ht
        · by_cases hg1_0 : g1 = 0
          · have hB1_eq : B1 = B0 := by simp only [B1, hg0 hg1_0, rowTr_one_eq]
            rw [hB1_eq]; exact hgs t ht
          · by_cases ht_j1 : t = j' - 1
            · subst ht_j1
              have hcombo1' : ∀ col : Fin k, (g1 : ℚ) * (B1 ⟨j' - 1, by omega⟩ col : ℚ) =
                  ∑ t ∈ Finset.Ico (j' - 1) c,
                    if h : t < k then (x_init t : ℚ) * (B_init ⟨t, h⟩ col : ℚ) else 0 := by
                intro col; have := hcombo1 col; rwa [hx1_eq] at this
              exact le_trans
                (gsSqQ_primal_upper_of_combo B_init B1 hdet0 hdet1 (by omega) (by omega) hck
                  hpre1 x_init hg1_0 hcombo1')
                hpr
            · have ht_j : t = j' := by omega
              subst t
              exact primal_adj2_gsSqQ_j_le B0 hdet (by omega) hj'k hU1 hg1_0 hinv hgcd
                (hgs (j' - 1) (by omega)) (hgs j' hj'k)
    exact ih hdet1 (by omega) (by omega) hpre1 hx1_pre hcombo1 hgs1

/-- **Exact 0-bit-growth primal Euclid theorem:**
if `B'` is obtained from `B0` by `IsPrimalEuclidChain k a (c - 1) B0 B' x`,
`∀ t < k, gsSqQ B0 t ≤ M_gs`, and `primalSqNormQ B0 a c x ≤ M_gs`,
then `∀ t < k, gsSqQ B' t ≤ M_gs` with **zero** growth! -/
theorem primal_euclid_gsSqQ_le (B0 B' : Fin k → Fin k → ℤ) (x : ℕ → ℤ)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    {a c : ℕ} (hac : a < c) (hck : c ≤ k)
    {M_gs : ℚ}
    (hgs0 : ∀ t (ht : t < k), gsSqQ B0 t ht ≤ M_gs)
    (hpr : primalSqNormQ B0 a c x ≤ M_gs)
    (hc : IsPrimalEuclidChain k a (c - 1) B0 B' x) :
    ∀ t (ht : t < k), gsSqQ B' t ht ≤ M_gs := by
  refine primal_euclid_chain_gsSqQ_le_aux B0 B0 B' x x hdet0 hdet0 (by omega) (by omega) hck
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun col => ?_) hgs0 hpr hc
  have hico : Finset.Ico (c - 1) c = {c - 1} := by
    ext t; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hico, Finset.sum_singleton, dif_pos (by omega)]

end PrimalEuclidGSBounds

section DualEuclidGSBounds

variable {k : ℕ}

/-- Pairing of `dualVec B0 a c y` with row `i < c` of `B0`. -/
theorem dualVec_pair_row (B0 : Fin k → Fin k → ℤ) (hdet0 : (Matrix.of B0).det ≠ 0)
    {a c : ℕ} (hc : c ≤ k) (y : ℕ → ℤ) (i : Fin k) (hic : i.val < c) :
    ∑ r : Fin k, dualVec B0 a c y r * (B0 i r : ℚ) =
      if a ≤ i.val then (y i.val : ℚ) else 0 := by
  have hSk : ∀ j ∈ Finset.Ico a c, j < k := fun j hj =>
    lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hc
  have hTk : ∀ l ∈ Finset.range (i.val + 1), l < k := fun l hl => by
    have := Finset.mem_range.mp hl; omega
  have hlin := lin_dot B0 hdet0 (Finset.Ico a c) (Finset.range (i.val + 1)) hSk hTk
    (fun j => dualW B0 a y j / gsSqN B0 j) (fun l => uN B0 l i.val)
  have he1 : ∑ r : Fin k, dualVec B0 a c y r * (B0 i r : ℚ) =
      ∑ r : Fin k, (∑ j ∈ Finset.Ico a c, (dualW B0 a y j / gsSqN B0 j) * bsN B0 j r) *
        (∑ l ∈ Finset.range (i.val + 1), uN B0 l i.val * bsN B0 l r) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [dualVec]
    rw [row_expand B0 i.isLt r]
  rw [he1, hlin, eval_diag]
  by_cases hai : a ≤ i.val
  · rw [if_pos hai]
    have hinter : Finset.Ico a c ∩ Finset.range (i.val + 1) = Finset.Ico a (i.val + 1) := by
      ext x; simp only [Finset.mem_inter, Finset.mem_Ico, Finset.mem_range]; omega
    rw [hinter, y_eq_sum_w B0 i.isLt hai y]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k := lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 (by omega)
    have hne : gsSqN B0 j ≠ 0 := (gsSqN_pos B0 hdet0 hjk).ne'
    field_simp
  · rw [if_neg hai]
    have hinter : Finset.Ico a c ∩ Finset.range (i.val + 1) = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_Ico, Finset.mem_range,
        Finset.notMem_empty, iff_false]; omega
    rw [hinter, Finset.sum_empty]

/-- Truncated `dualVec B0 a (q + 1) y` pairs identically with `dualVec B0 a c y` on every row `i ≤ q`
of `B = rowTr B0 U` (`IsWindowUnimodular k a (q + 1) U`). -/
private theorem dualVec_trunc_pair_eq (B0 : Fin k → Fin k → ℤ) (hdet0 : (Matrix.of B0).det ≠ 0)
    {a q c : ℕ} (haq : a ≤ q) (hqc : q < c) (hc : c ≤ k)
    {U : Matrix (Fin k) (Fin k) ℤ} (hU : IsWindowUnimodular k a (q + 1) U)
    (y : ℕ → ℤ) (i : Fin k) (hiq : i.val ≤ q) :
    ∑ r : Fin k, dualVec B0 a (q + 1) y r * (rowTr B0 U i r : ℚ) =
      ∑ r : Fin k, dualVec B0 a c y r * (rowTr B0 U i r : ℚ) := by
  have hdiff : ∀ r : Fin k, dualVec B0 a c y r - dualVec B0 a (q + 1) y r =
      ∑ m ∈ Finset.Ico (q + 1) c, (dualW B0 a y m / gsSqN B0 m) * bsN B0 m r := by
    intro r
    unfold dualVec
    have hadd := Finset.sum_Ico_consecutive
      (f := fun m => (dualW B0 a y m / gsSqN B0 m) * bsN B0 m r)
      (by omega : a ≤ q + 1) (by omega : q + 1 ≤ c)
    linarith
  have hzero : ∑ r : Fin k, (dualVec B0 a c y r - dualVec B0 a (q + 1) y r) * (rowTr B0 U i r : ℚ) = 0 := by
    have hU0 : ∀ t : Fin k, q < t.val → (U t i : ℚ) = 0 := by
      intro t ht
      by_cases hai : a ≤ i.val
      · exact_mod_cast hU.zero_below i hai (by omega) t (by omega)
      · have h1 := hU.id_outside i (by omega) t
        rw [if_neg (fun heq => by subst heq; omega)] at h1
        exact_mod_cast h1
    have horth : ∀ m ∈ Finset.Ico (q + 1) c, ∀ t : Fin k, t.val ≤ q →
        ∑ r : Fin k, bsN B0 m r * (B0 t r : ℚ) = 0 := by
      intro m hm t ht
      have hmk : m < k := lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hc
      have hmq : q < m := by have := (Finset.mem_Ico.mp hm).1; omega
      have hlin := lin_dot B0 hdet0 {m} (Finset.range (t.val + 1))
        (fun l hl => by simp at hl; subst hl; exact hmk)
        (fun l hl => by have := Finset.mem_range.mp hl; omega)
        (fun _ => 1) (fun l => uN B0 l t.val)
      have he1 : ∑ r : Fin k, bsN B0 m r * (B0 t r : ℚ) =
          ∑ r : Fin k, (∑ l ∈ ({m} : Finset ℕ), (1 : ℚ) * bsN B0 l r) *
            (∑ l ∈ Finset.range (t.val + 1), uN B0 l t.val * bsN B0 l r) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [row_expand B0 t.isLt r, Finset.sum_singleton, one_mul]
      rw [he1, hlin, eval_diag]
      have hinter : ({m} : Finset ℕ) ∩ Finset.range (t.val + 1) = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_range,
          Finset.notMem_empty, iff_false]; rintro ⟨rfl, h2⟩; omega
      rw [hinter, Finset.sum_empty]
    calc ∑ r : Fin k, (dualVec B0 a c y r - dualVec B0 a (q + 1) y r) * (rowTr B0 U i r : ℚ)
        = ∑ r : Fin k, (∑ m ∈ Finset.Ico (q + 1) c, (dualW B0 a y m / gsSqN B0 m) * bsN B0 m r) *
            (∑ t : Fin k, (U t i : ℚ) * (B0 t r : ℚ)) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hdiff r]; simp only [rowTr, Int.cast_sum, Int.cast_mul]
      _ = ∑ m ∈ Finset.Ico (q + 1) c, (dualW B0 a y m / gsSqN B0 m) *
            (∑ t : Fin k, (U t i : ℚ) * (∑ r : Fin k, bsN B0 m r * (B0 t r : ℚ))) := by
          calc ∑ r : Fin k, (∑ m ∈ Finset.Ico (q + 1) c, (dualW B0 a y m / gsSqN B0 m) * bsN B0 m r) *
                (∑ t : Fin k, (U t i : ℚ) * (B0 t r : ℚ))
              = ∑ r : Fin k, ∑ m ∈ Finset.Ico (q + 1) c,
                  ((dualW B0 a y m / gsSqN B0 m) * bsN B0 m r) *
                    (∑ t : Fin k, (U t i : ℚ) * (B0 t r : ℚ)) :=
                Finset.sum_congr rfl fun r _ => Finset.sum_mul _ _ _
            _ = ∑ m ∈ Finset.Ico (q + 1) c, ∑ r : Fin k,
                  ((dualW B0 a y m / gsSqN B0 m) * bsN B0 m r) *
                    (∑ t : Fin k, (U t i : ℚ) * (B0 t r : ℚ)) := Finset.sum_comm
            _ = ∑ m ∈ Finset.Ico (q + 1) c, (dualW B0 a y m / gsSqN B0 m) *
                  (∑ r : Fin k, ∑ t : Fin k, (U t i : ℚ) * (bsN B0 m r * (B0 t r : ℚ))) := by
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => by ring
            _ = ∑ m ∈ Finset.Ico (q + 1) c, (dualW B0 a y m / gsSqN B0 m) *
                  (∑ t : Fin k, (U t i : ℚ) * (∑ r : Fin k, bsN B0 m r * (B0 t r : ℚ))) := by
                refine Finset.sum_congr rfl fun m _ => ?_
                congr 1; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := Finset.sum_eq_zero fun m hm => by
          have h0 : ∑ t : Fin k, (U t i : ℚ) * (∑ r : Fin k, bsN B0 m r * (B0 t r : ℚ)) = 0 :=
            Finset.sum_eq_zero fun t _ => by
              by_cases ht : t.val ≤ q
              · rw [horth m hm t ht, mul_zero]
              · rw [hU0 t (by omega), zero_mul]
          rw [h0, mul_zero]
  have hsub : (∑ r : Fin k, dualVec B0 a c y r * (rowTr B0 U i r : ℚ)) -
      (∑ r : Fin k, dualVec B0 a (q + 1) y r * (rowTr B0 U i r : ℚ)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    simpa only [sub_mul] using hzero
  linarith

/-- Strengthened dual norm lower bound: if `g.natAbs = Finset.gcd (Finset.Ico a q1) (fun m => (y m).natAbs)`
with `g ≠ 0` and `gsSqQ B0 t ≤ M_0` on `[a, q1)`, then `(g : ℚ) ^ 2 ≤ M_0 * dualSqNormQ B0 a q1 y`.
This cancels the `g ^ 2` factor in `gsSqQ_dual_prefix_exact` cleanly! -/
theorem dualSqNormQ_ge_sq_div_M_gs (B0 : Fin k → Fin k → ℤ) (hdet0 : (Matrix.of B0).det ≠ 0)
    {a q1 : ℕ} (hq1 : q1 ≤ k) (y : ℕ → ℤ) {g : ℤ} (hg : g ≠ 0)
    (hgcd : g.natAbs = Finset.gcd (Finset.Ico a q1) (fun m => (y m).natAbs))
    {M_0 : ℚ} (hM_pos : 0 < M_0)
    (hgs : ∀ t ∈ Finset.Ico a q1, ∀ ht : t < k, gsSqQ B0 t ht ≤ M_0) :
    (g : ℚ) ^ 2 ≤ M_0 * dualSqNormQ B0 a q1 y := by
  have hnz : ∃ t ∈ Finset.Ico a q1, y t ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hg0 : g.natAbs = 0 := by
      rw [hgcd, Finset.gcd_eq_zero_iff]
      intro m hm; simp [hall m hm]
    exact hg (Int.natAbs_eq_zero.mp hg0)
  have hS_ne : ((Finset.Ico a q1).filter fun t => y t ≠ 0).Nonempty := by
    obtain ⟨t, ht, hyt⟩ := hnz
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, hyt⟩⟩
  let m := ((Finset.Ico a q1).filter fun t => y t ≠ 0).min' hS_ne
  have hm_mem : m ∈ (Finset.Ico a q1).filter fun t => y t ≠ 0 := Finset.min'_mem _ hS_ne
  have hm_ico : m ∈ Finset.Ico a q1 := (Finset.mem_filter.mp hm_mem).1
  have hm_nz : y m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have hm_lt : m < k := lt_of_lt_of_le (Finset.mem_Ico.mp hm_ico).2 hq1
  have hm_min : ∀ s ∈ Finset.Ico a (m + 1), s < m → y s = 0 := by
    intro s hs hsm
    by_contra hne
    have hs_ico : s ∈ Finset.Ico a q1 := by
      simp only [Finset.mem_Ico] at hs hm_ico ⊢; omega
    have hle : m ≤ s := Finset.min'_le _ s (Finset.mem_filter.mpr ⟨hs_ico, hne⟩)
    omega
  have hw_m : dualW B0 a y m = (y m : ℚ) := by
    unfold dualW
    rw [Finset.sum_eq_single m]
    · rw [gsVn_self B0 hm_lt, one_mul]
    · intro s hs hsm
      have hlt : s < m := by simp only [Finset.mem_Ico] at hs; omega
      rw [hm_min s hs hlt, Int.cast_zero, mul_zero]
    · intro h; exfalso; apply h; simp only [Finset.mem_Ico] at hm_ico ⊢; omega
  have hterm : dualW B0 a y m ^ 2 / gsSqN B0 m ≤ dualSqNormQ B0 a q1 y := by
    rw [dualSqNormQ_eq_sum_w B0 hdet0 hq1 y]
    exact Finset.single_le_sum (fun i hi =>
      div_nonneg (sq_nonneg _) (gsSqN_pos B0 hdet0 (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hq1)).le) hm_ico
  rw [hw_m, ← gsSqQ_eq_gsSqN B0 hm_lt] at hterm
  have hgs_m_pos : 0 < gsSqQ B0 m hm_lt := (bStar_props B0 hdet0 m hm_lt).2.1
  have hgs_m_le : gsSqQ B0 m hm_lt ≤ M_0 := hgs m hm_ico hm_lt
  have hdvd : g.natAbs ∣ (y m).natAbs := by
    rw [hgcd]; exact Finset.gcd_dvd hm_ico
  have hleN : g.natAbs ≤ (y m).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hm_nz) hdvd
  have hg2_le : (g : ℚ) ^ 2 ≤ (y m : ℚ) ^ 2 := by
    have h1 : (g : ℤ) ^ 2 ≤ (y m : ℤ) ^ 2 := by
      rw [← Int.natAbs_sq g, ← Int.natAbs_sq (y m)]
      exact_mod_cast Nat.pow_le_pow_left hleN 2
    exact_mod_cast h1
  have hdiv : (g : ℚ) ^ 2 / M_0 ≤ (y m : ℚ) ^ 2 / gsSqQ B0 m hm_lt := by
    rw [div_le_div_iff₀ hM_pos hgs_m_pos]
    nlinarith [sq_nonneg (g : ℚ)]
  have hle : (g : ℚ) ^ 2 / M_0 ≤ dualSqNormQ B0 a q1 y := le_trans hdiv hterm
  have hmul := mul_le_mul_of_nonneg_left hle hM_pos.le
  rwa [mul_div_cancel₀ _ hM_pos.ne'] at hmul

private theorem dual_euclid_chain_gsSqQ_le_aux {a c j : ℕ}
    (B_init B B' : Fin k → Fin k → ℤ) (y_init y : ℕ → ℤ)
    (hdet0 : (Matrix.of B_init).det ≠ 0) (hdet : (Matrix.of B).det ≠ 0)
    (haj : a ≤ j) (hjc : j < c) (hck : c ≤ k)
    (hU_pre : ∃ U_pre : Matrix (Fin k) (Fin k) ℤ,
      IsWindowUnimodular k a (j + 1) U_pre ∧ B = rowTr B_init U_pre)
    (hzero_id : y j = 0 → B = B_init)
    (hy_rest : ∀ t, j < t → t < c → y t = y_init t)
    (hy_gcd : (y j).natAbs = Finset.gcd (Finset.Ico a (j + 1)) (fun m => (y_init m).natAbs))
    (hpair : ∀ i : Fin k, i.val < c →
      ∑ r : Fin k, dualVec B_init a c y_init r * (B i r : ℚ) =
        if i.val < j then 0 else if i.val = j then (y j : ℚ) else (y_init i.val : ℚ))
    {M_0 : ℚ} (hM_pos : 0 < M_0)
    (hgs0 : ∀ t (ht : t < k), gsSqQ B_init t ht ≤ M_0)
    (hc : IsDualEuclidChain k a c j B B' y) :
    (∀ t (ht : t < k) (ht1 : j ≤ t) (ht2 : t < c - 1),
      gsSqQ B' t ht ≤ max M_0 ((gsSqQ B_init (t + 1) (by omega) * dualSqNormQ B_init a c y_init) * M_0)) ∧
    gsSqQ B' (c - 1) (by omega) ≤ M_0 ∧
    (dualSqNormQ B_init a c y_init ≤ 1 / gsSqQ B_init (c - 1) (by omega) →
      gsSqQ B_init (c - 1) (by omega) ≤ gsSqQ B' (c - 1) (by omega)) ∧
    (∏ t : Fin k, gsSqQ B' t.val t.isLt = ∏ t : Fin k, gsSqQ B t.val t.isLt) := by
  induction hc with
  | base B_end y_end =>
    refine ⟨fun t _ h1 h2 => by omega, ?_, ?_, rfl⟩
    · by_cases hy0 : y_end (c - 1) = 0
      · rw [hzero_id hy0]; exact hgs0 (c - 1) (by omega)
      · obtain ⟨U_pre, hU_w, hB_eq⟩ := hU_pre
        have hsub : (c - 1) + 1 = c := by omega
        have hU_c : IsWindowUnimodular k a ((c - 1) + 1) U_pre := hU_w
        have hpair_c : ∀ i : Fin k, i.val ≤ c - 1 →
            ∑ r : Fin k, dualVec B_init a ((c - 1) + 1) y_init r * (rowTr B_init U_pre i r : ℚ) =
              if i.val = c - 1 then (y_end (c - 1) : ℚ) else 0 := by
          intro i hi
          rw [hsub, ← hB_eq, hpair i (by omega)]
          split_ifs <;> first | rfl | omega
        have hexact := gsSqQ_dual_prefix_exact B_init hdet0 (a := a) (q := c - 1)
          (by omega) (by omega) hU_c y_init hy0 hpair_c
        rw [hsub, ← hB_eq] at hexact
        have hlow := dualSqNormQ_ge_sq_div_M_gs B_init hdet0 (a := a) (q1 := c) hck y_init hy0
          (by rwa [hsub] at hy_gcd) hM_pos (fun t _ ht => hgs0 t ht)
        have hdsn_pos : 0 < dualSqNormQ B_init a c y_init := by
          have hg2_pos : (0 : ℚ) < (y_end (c - 1) : ℚ) ^ 2 := by
            have : (y_end (c - 1) : ℚ) ≠ 0 := by exact_mod_cast hy0
            positivity
          nlinarith
        nlinarith
    · intro hdual
      by_cases hy0 : y_end (c - 1) = 0
      · rw [hzero_id hy0]
      · obtain ⟨U_pre, hU_w, hB_eq⟩ := hU_pre
        have hsub : (c - 1) + 1 = c := by omega
        have hpair_c : ∀ i : Fin k, i.val ≤ c - 1 →
            ∑ r : Fin k, dualVec B_init a ((c - 1) + 1) y_init r * (rowTr B_init U_pre i r : ℚ) =
              if i.val = c - 1 then (y_end (c - 1) : ℚ) else 0 := by
          intro i hi
          rw [hsub, ← hB_eq, hpair i (by omega)]
          split_ifs <;> first | rfl | omega
        have hexact := gsSqQ_dual_prefix_exact B_init hdet0 (a := a) (q := c - 1)
          (by omega) (by omega) hU_w y_init hy0 hpair_c
        rw [hsub, ← hB_eq] at hexact
        have hg2 : (1 : ℚ) ≤ (y_end (c - 1) : ℚ) ^ 2 := by
          have h1 : (1 : ℤ) ≤ |y_end (c - 1)| := Int.one_le_abs hy0
          have h2 : (1 : ℤ) ≤ y_end (c - 1) ^ 2 := by nlinarith [sq_abs (y_end (c - 1))]
          exact_mod_cast h2
        have hgs_c1_pos : 0 < gsSqQ B_init (c - 1) (by omega) :=
          (bStar_props B_init hdet0 (c - 1) (by omega)).2.1
        have hgs_end_pos : 0 < gsSqQ B_end (c - 1) (by omega) :=
          (bStar_props B_end hdet (c - 1) (by omega)).2.1
        have h1 : dualSqNormQ B_init a c y_init * gsSqQ B_init (c - 1) (by omega) ≤ 1 := by
          have := mul_le_mul_of_nonneg_right hdual hgs_c1_pos.le
          rwa [one_div_mul_cancel hgs_c1_pos.ne'] at this
        have h2 : dualSqNormQ B_init a c y_init * gsSqQ B_init (c - 1) (by omega) ≤
            dualSqNormQ B_init a c y_init * gsSqQ B_end (c - 1) (by omega) := by
          linarith
        have hdsn_pos : 0 < dualSqNormQ B_init a c y_init := by nlinarith
        nlinarith
  | @step j' haj' hj1c hck' B0 Bf y0 y1 U1 hU1 g1 hinv hgcd hg0 hy1_eq hy1_oth hrest ih =>
    let B1 := rowTr B0 U1
    have hdet1 : (Matrix.of B1).det ≠ 0 := det_rowTr_ne B0 hU1 hdet
    obtain ⟨U_pre, hU_w, hB0_eq⟩ := hU_pre
    have hU_pre1 : ∃ U_pre1 : Matrix (Fin k) (Fin k) ℤ,
        IsWindowUnimodular k a (j' + 1 + 1) U_pre1 ∧ B1 = rowTr B_init U_pre1 := by
      refine ⟨U_pre * U1, ?_, by rw [← rowTr_mul_eq, ← hB0_eq]⟩
      exact (isWindowUnimodular_mono hU_w (le_refl a) (by omega)).mul
        (isWindowUnimodular_mono hU1 haj' (by omega))
    have hzero1 : y1 (j' + 1) = 0 → B1 = B_init := by
      intro hy1_0
      have hg1_0 : g1 = 0 := by rwa [hy1_eq] at hy1_0
      have hy0_0 : y0 j' = 0 := by
        have h1 : Nat.gcd (y0 j').natAbs (y0 (j' + 1)).natAbs = 0 := by
          rw [← hgcd, hg1_0]; rfl
        exact Int.natAbs_eq_zero.mp (Nat.gcd_eq_zero_iff.mp h1).1
      simp only [B1, hg0 hg1_0, rowTr_one_eq, hzero_id hy0_0]
    have hy1_rest : ∀ t, j' + 1 < t → t < c → y1 t = y_init t := by
      intro t ht1 ht2
      rw [hy1_oth t ht1 ht2]
      exact hy_rest t (by omega) ht2
    have hy1_gcd : (y1 (j' + 1)).natAbs =
        Finset.gcd (Finset.Ico a (j' + 1 + 1)) (fun m => (y_init m).natAbs) := by
      have hico : Finset.Ico a (j' + 1 + 1) = insert (j' + 1) (Finset.Ico a (j' + 1)) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hy1_eq, hgcd, hico, Finset.gcd_insert, ← hy_gcd, hy_rest (j' + 1) (by omega) hj1c]
      exact Nat.gcd_comm _ _
    have hpair1 : ∀ i : Fin k, i.val < c →
        ∑ r : Fin k, dualVec B_init a c y_init r * (B1 i r : ℚ) =
          if i.val < j' + 1 then 0 else if i.val = j' + 1 then (y1 (j' + 1) : ℚ) else (y_init i.val : ℚ) := by
      let v_int : Fin k → ℤ := fun t =>
        if t.val < j' then 0 else if t.val = j' then y0 j' else if t.val < c then y_init t.val else 0
      have hv_j : v_int ⟨j', by omega⟩ = y0 j' := by simp [v_int]
      have hv_j1 : v_int ⟨j' + 1, by omega⟩ = y0 (j' + 1) := by
        simp [v_int, hj1c, hy_rest (j' + 1) (by omega) hj1c]
      obtain ⟨hact_j, hact_j1, hact_oth⟩ := hinv v_int hv_j hv_j1
      intro i hic
      have hU_ge_c : ∀ t : Fin k, c ≤ t.val → (U1 t i : ℚ) = 0 := by
        intro t ht
        by_cases hiw : j' ≤ i.val ∧ i.val < j' + 2
        · exact_mod_cast hU1.zero_below i hiw.1 hiw.2 t (by omega)
        · have h1 := hU1.id_outside i hiw t
          rw [if_neg (fun heq => by subst heq; omega)] at h1
          exact_mod_cast h1
      have hsum : ∑ r : Fin k, dualVec B_init a c y_init r * (B1 i r : ℚ) =
          ((U1ᵀ *ᵥ v_int) i : ℚ) := by
        calc ∑ r : Fin k, dualVec B_init a c y_init r * (B1 i r : ℚ)
            = ∑ r : Fin k, ∑ t : Fin k, (U1 t i : ℚ) * (dualVec B_init a c y_init r * (B0 t r : ℚ)) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              simp only [B1, rowTr, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ => by ring
          _ = ∑ t : Fin k, (U1 t i : ℚ) * (∑ r : Fin k, dualVec B_init a c y_init r * (B0 t r : ℚ)) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ t : Fin k, (U1 t i : ℚ) * (v_int t : ℚ) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              by_cases htc : t.val < c
              · rw [hpair t htc]
                simp only [v_int, htc, ite_true]
                split_ifs <;> simp
              · rw [hU_ge_c t (by omega), zero_mul, zero_mul]
          _ = ((U1ᵀ *ᵥ v_int) i : ℚ) := by
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul]
      rw [hsum]
      by_cases hi_j : i.val = j'
      · have hi_eq : i = ⟨j', by omega⟩ := Fin.ext hi_j
        rw [hi_eq, hact_j]; simp [hi_j]
      · by_cases hi_j1 : i.val = j' + 1
        · have hi_eq : i = ⟨j' + 1, by omega⟩ := Fin.ext hi_j1
          rw [hi_eq, hact_j1, hy1_eq]; simp [hi_j1]
        · have hne1 : i ≠ ⟨j', by omega⟩ := fun h => hi_j (congrArg Fin.val h)
          have hne2 : i ≠ ⟨j' + 1, by omega⟩ := fun h => hi_j1 (congrArg Fin.val h)
          rw [hact_oth i hne1 hne2]
          simp only [v_int, hic, ite_true]
          by_cases hlt : i.val < j'
          · simp [hlt, show i.val < j' + 1 by omega]
          · simp [hlt, hi_j, show ¬i.val < j' + 1 by omega, hi_j1]
    obtain ⟨ih_mid, ih_last, ih_lb, ih_prod⟩ :=
      ih hdet1 (by omega) hj1c hU_pre1 hzero1 hy1_rest hy1_gcd hpair1
    have hprod_step : ∏ t : Fin k, gsSqQ B1 t.val t.isLt = ∏ t : Fin k, gsSqQ B0 t.val t.isLt := by
      let i0 : Fin k := ⟨j', by omega⟩
      let i1 : Fin k := ⟨j' + 1, by omega⟩
      have hne : i0 ≠ i1 := fun h => by
        have hv := congrArg Fin.val h
        dsimp only [i0, i1] at hv; omega
      have hsplit1 : ∏ t : Fin k, gsSqQ B1 t.val t.isLt =
          (gsSqQ B1 j' (by omega) * gsSqQ B1 (j' + 1) (by omega)) *
            ∏ t ∈ (Finset.univ.erase i0).erase i1, gsSqQ B1 t.val t.isLt := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
            ← Finset.mul_prod_erase (Finset.univ.erase i0) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
        ring
      have hsplit0 : ∏ t : Fin k, gsSqQ B0 t.val t.isLt =
          (gsSqQ B0 j' (by omega) * gsSqQ B0 (j' + 1) (by omega)) *
            ∏ t ∈ (Finset.univ.erase i0).erase i1, gsSqQ B0 t.val t.isLt := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
            ← Finset.mul_prod_erase (Finset.univ.erase i0) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i1⟩)]
        ring
      rw [hsplit1, hsplit0, gsSqQ_rowTr_adj2_mul B0 hdet (j := j') (by omega) hU1]
      congr 1
      refine Finset.prod_congr rfl fun t ht => ?_
      have ht1 : t ≠ i1 := (Finset.mem_erase.mp ht).1
      have ht0 : t ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      have hne0 : t.val ≠ j' := fun h => ht0 (Fin.ext h)
      have hne1 : t.val ≠ j' + 1 := fun h => ht1 (Fin.ext h)
      by_cases hlt : t.val < j'
      · exact gsSqQ_rowTr_outside_lt B0 hU1 t.isLt hlt
      · exact gsSqQ_rowTr_outside_ge B0 hdet hU1 t.isLt (by omega)
    refine ⟨?_, ih_last, ih_lb, ih_prod.trans hprod_step⟩
    intro t ht hjt htc1
    by_cases hteq : t = j'
    · subst t
      have hBf_j : gsSqQ Bf j' ht = gsSqQ B1 j' ht :=
        hrest.gsSqQ_outside hdet1 ht (Or.inl (by omega))
      rw [hBf_j]
      have hB0_j_le : gsSqQ B0 j' ht ≤ M_0 := by
        by_cases hy0_0 : y0 j' = 0
        · rw [hzero_id hy0_0]; exact hgs0 j' ht
        · have hpair_j : ∀ i : Fin k, i.val ≤ j' →
              ∑ r : Fin k, dualVec B_init a (j' + 1) y_init r * (rowTr B_init U_pre i r : ℚ) =
                if i.val = j' then (y0 j' : ℚ) else 0 := by
            intro i hi
            rw [dualVec_trunc_pair_eq B_init hdet0 haj' (by omega) hck' hU_w y_init i hi,
                ← hB0_eq, hpair i (by omega)]
            split_ifs <;> first | rfl | omega
          have hexact := gsSqQ_dual_prefix_exact B_init hdet0 haj' ht hU_w y_init hy0_0 hpair_j
          rw [← hB0_eq] at hexact
          have hlow := dualSqNormQ_ge_sq_div_M_gs B_init hdet0 (a := a) (q1 := j' + 1) (by omega)
            y_init hy0_0 hy_gcd hM_pos (fun s _ hs => hgs0 s hs)
          have hdsn_pos : 0 < dualSqNormQ B_init a (j' + 1) y_init := by
            have hg2_pos : (0 : ℚ) < (y0 j' : ℚ) ^ 2 := by
              have : (y0 j' : ℚ) ≠ 0 := by exact_mod_cast hy0_0
              positivity
            nlinarith
          nlinarith
      by_cases hg1_0 : g1 = 0
      · have hB1_eq : B1 = B0 := by simp only [B1, hg0 hg1_0, rowTr_one_eq]
        rw [hB1_eq]
        exact le_trans hB0_j_le (le_max_left _ _)
      · have hBj1_eq : gsSqQ B0 (j' + 1) (by omega) = gsSqQ B_init (j' + 1) (by omega) := by
          rw [hB0_eq]
          exact gsSqQ_rowTr_outside_ge B_init hdet0 hU_w (by omega) (le_refl _)
        have hpair_j1 : ∀ i : Fin k, i.val ≤ j' + 1 →
            ∑ r : Fin k, dualVec B_init a c y_init r * (B1 i r : ℚ) =
              if i.val = j' + 1 then (g1 : ℚ) else 0 := by
          intro i hi
          rw [hpair1 i (by omega), hy1_eq]
          split_ifs <;> first | rfl | omega
        have hlow := gsSqQ_dual_lower_of_pairing B_init B1 hdet0 hdet1 (by omega) hj1c hck'
          y_init hg1_0 hpair_j1
        have hstep := gsSqQ_dual_adj2_step B_init B0 hdet (j := j') (by omega) hU1 hBj1_eq hlow
        have hg1_sq : (1 : ℚ) ≤ (g1 : ℚ) ^ 2 := by
          have h1 : (1 : ℤ) ≤ |g1| := Int.one_le_abs hg1_0
          have h2 : (1 : ℤ) ≤ g1 ^ 2 := by nlinarith [sq_abs g1]
          exact_mod_cast h2
        have hdsn_nn : 0 ≤ dualSqNormQ B_init a c y_init := by
          rw [dualSqNormQ_eq_norm B_init hdet0 hck' y_init]
          exact Finset.sum_nonneg fun r _ => mul_self_nonneg _
        have hdiv_le : dualSqNormQ B_init a c y_init / (g1 : ℚ) ^ 2 ≤ dualSqNormQ B_init a c y_init :=
          div_le_self hdsn_nn hg1_sq
        have hgs_j1_nn : 0 ≤ gsSqQ B_init (j' + 1) (by omega) :=
          (bStar_props B_init hdet0 (j' + 1) (by omega)).2.1.le
        have hB0_j_nn : 0 ≤ gsSqQ B0 j' ht := (bStar_props B0 hdet j' ht).2.1.le
        refine le_trans ?_ (le_max_right _ _)
        calc gsSqQ B1 j' ht
            ≤ (gsSqQ B_init (j' + 1) (by omega) * (dualSqNormQ B_init a c y_init / (g1 : ℚ) ^ 2)) *
                gsSqQ B0 j' ht := hstep
          _ ≤ (gsSqQ B_init (j' + 1) (by omega) * dualSqNormQ B_init a c y_init) * M_0 := by
              have h1 : gsSqQ B_init (j' + 1) (by omega) * (dualSqNormQ B_init a c y_init / (g1 : ℚ) ^ 2) ≤
                  gsSqQ B_init (j' + 1) (by omega) * dualSqNormQ B_init a c y_init :=
                mul_le_mul_of_nonneg_left hdiv_le hgs_j1_nn
              exact mul_le_mul h1 hB0_j_le hB0_j_nn (mul_nonneg hgs_j1_nn hdsn_nn)
    · exact ih_mid t ht (by omega) htc1

/-- General per-index `gsSqQ` and determinant-product theorem for `IsDualEuclidChain`. -/
theorem dual_euclid_gsSqQ_le (B0 B' : Fin k → Fin k → ℤ) (y : ℕ → ℤ)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    {a c : ℕ} (hac : a < c) (hck : c ≤ k)
    {M_0 : ℚ} (hM_pos : 0 < M_0)
    (hgs0 : ∀ t (ht : t < k), gsSqQ B0 t ht ≤ M_0)
    (hc : IsDualEuclidChain k a c a B0 B' y) :
    (∀ t (ht : t < k), t < a ∨ c ≤ t → gsSqQ B' t ht = gsSqQ B0 t ht) ∧
    (∀ t (ht : t < k) (ht1 : a ≤ t) (ht2 : t < c - 1),
      gsSqQ B' t ht ≤ max M_0 ((gsSqQ B0 (t + 1) (by omega) * dualSqNormQ B0 a c y) * M_0)) ∧
    gsSqQ B' (c - 1) (by omega) ≤ M_0 ∧
    (dualSqNormQ B0 a c y ≤ 1 / gsSqQ B0 (c - 1) (by omega) →
      gsSqQ B0 (c - 1) (by omega) ≤ gsSqQ B' (c - 1) (by omega)) ∧
    (∏ t : Fin k, gsSqQ B' t.val t.isLt = ∏ t : Fin k, gsSqQ B0 t.val t.isLt) := by
  have haux := dual_euclid_chain_gsSqQ_le_aux B0 B0 B' y y hdet0 hdet0 (le_refl a) hac hck
    ⟨1, IsWindowUnimodular.one k a (a + 1), (rowTr_one_eq B0).symm⟩
    (fun _ => rfl)
    (fun _ _ _ => rfl)
    (by
      have hico : Finset.Ico a (a + 1) = {a} := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      rw [hico, Finset.gcd_singleton]; simp)
    (fun i hic => by
      rw [dualVec_pair_row B0 hdet0 hck y i hic]
      split_ifs with h1 h2 h3 <;> first | rfl | omega | simp [h3])
    hM_pos hgs0 hc
  exact ⟨fun t ht hout => hc.gsSqQ_outside hdet0 ht hout, haux.1, haux.2.1, haux.2.2.1, haux.2.2.2⟩

/-- Helper: Lovász ratio chain `gsSqQ B0 i ≤ (50 / 37) ^ (j - i) * gsSqQ B0 j` for `i ≤ j < k`. -/
private theorem gsSqQ_le_lovasz_pow (B0 : Fin k → Fin k → ℤ)
    (hlll : ∀ t (ht : t + 1 < k), (37 : ℚ) / 50 * gsSqQ B0 t (by omega) ≤ gsSqQ B0 (t + 1) ht) :
    ∀ {i j : ℕ} (hij : i ≤ j) (hjk : j < k),
      gsSqQ B0 i (by omega) ≤ ((50 : ℚ) / 37) ^ (j - i) * gsSqQ B0 j hjk := by
  intro i j hij hjk
  induction hdiff : j - i generalizing i with
  | zero =>
    have heq : i = j := by omega
    subst heq; simp
  | succ d ih =>
    have hi1 : i + 1 < k := by omega
    have hstep : gsSqQ B0 i (by omega) ≤ ((50 : ℚ) / 37) * gsSqQ B0 (i + 1) hi1 := by
      have h := hlll i hi1; linarith
    have hrest := ih (i := i + 1) (by omega) (by omega)
    calc gsSqQ B0 i (by omega)
        ≤ ((50 : ℚ) / 37) * gsSqQ B0 (i + 1) hi1 := hstep
      _ ≤ ((50 : ℚ) / 37) * (((50 : ℚ) / 37) ^ d * gsSqQ B0 j hjk) :=
          mul_le_mul_of_nonneg_left hrest (by norm_num)
      _ = ((50 : ℚ) / 37) ^ (d + 1) * gsSqQ B0 j hjk := by rw [pow_succ']; ring

/-- **Concrete `dim-33` `DualEuclidInsert(23, 33)` theorem (op #1 of `ops33`):**
from an LLL-reduced basis `B0` with `gsSqQ B0 t ≤ 33 * 2^50` and a short dual vector `y`
(`dualSqNormQ B0 23 33 y ≤ 1 / gsSqQ B0 32`), `IsDualEuclidChain 33 23 33 23 B0 B' y` yields:
1. `∀ t < 33, gsSqQ B' t ≤ 2 ^ 59`
2. `∀ m ≤ 31, (bD (gramMat B') m : ℚ) ≤ 2 ^ 1723`
3. `(bD (gramMat B') 32 : ℚ) ≤ 2 ^ 1770`
4. `(bD (gramMat B') 33 : ℚ) ≤ 2 ^ 1817` -/
theorem dual_euclid_gsSqQ_23_33_le (B0 B' : Fin 33 → Fin 33 → ℤ) (y : ℕ → ℤ)
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    (hgs0 : ∀ t (ht : t < 33), gsSqQ B0 t ht ≤ 33 * (2 : ℚ) ^ 50)
    (hlll : ∀ t (ht : t + 1 < 33), (37 : ℚ) / 50 * gsSqQ B0 t (by omega) ≤ gsSqQ B0 (t + 1) ht)
    (hdual : dualSqNormQ B0 23 33 y ≤ 1 / gsSqQ B0 32 (by omega))
    (hc : IsDualEuclidChain 33 23 33 23 B0 B' y) :
    (∀ t (ht : t < 33), gsSqQ B' t ht ≤ (2 : ℚ) ^ 59) ∧
    (∀ m (hm : m ≤ 31), (bD (gramMat B') m : ℚ) ≤ (2 : ℚ) ^ 1723) ∧
    (bD (gramMat B') 32 : ℚ) ≤ (2 : ℚ) ^ 1770 ∧
    (bD (gramMat B') 33 : ℚ) ≤ (2 : ℚ) ^ 1817 := by
  let M0 : ℚ := 33 * (2 : ℚ) ^ 50
  have hM0_pos : 0 < M0 := by norm_num [M0]
  obtain ⟨hout, hmid, hlast, hlb_fn, hprod⟩ :=
    dual_euclid_gsSqQ_le B0 B' y hdet0 (a := 23) (c := 33) (by omega) (le_refl 33) hM0_pos hgs0 hc
  have hlb : gsSqQ B0 32 (by omega) ≤ gsSqQ B' 32 (by omega) := hlb_fn hdual
  have hgs32_pos : 0 < gsSqQ B0 32 (by omega) := (bStar_props B0 hdet0 32 (by omega)).2.1
  have hgs32'_pos : 0 < gsSqQ B' 32 (by omega) := (bStar_props B' hdet' 32 (by omega)).2.1
  -- Per-index upper bound on `t ∈ [23, 32)`.
  have hmid_pow : ∀ t (ht : t < 33), 23 ≤ t → t < 32 →
      gsSqQ B' t ht ≤ ((50 : ℚ) / 37) ^ (31 - t) * M0 := by
    intro t ht h23 h32
    have h1 := hmid t ht h23 h32
    have hlov := gsSqQ_le_lovasz_pow B0 hlll (i := t + 1) (j := 32) (by omega) (by omega)
    have hsub : 32 - (t + 1) = 31 - t := by omega
    rw [hsub] at hlov
    have hgs_t1_nn : 0 ≤ gsSqQ B0 (t + 1) (by omega) :=
      (bStar_props B0 hdet0 (t + 1) (by omega)).2.1.le
    have hratio : gsSqQ B0 (t + 1) (by omega) * dualSqNormQ B0 23 33 y ≤
        ((50 : ℚ) / 37) ^ (31 - t) := by
      calc gsSqQ B0 (t + 1) (by omega) * dualSqNormQ B0 23 33 y
          ≤ gsSqQ B0 (t + 1) (by omega) * (1 / gsSqQ B0 32 (by omega)) :=
            mul_le_mul_of_nonneg_left hdual hgs_t1_nn
        _ ≤ (((50 : ℚ) / 37) ^ (31 - t) * gsSqQ B0 32 (by omega)) * (1 / gsSqQ B0 32 (by omega)) :=
            mul_le_mul_of_nonneg_right hlov (by positivity)
        _ = ((50 : ℚ) / 37) ^ (31 - t) := by
            rw [mul_assoc, mul_one_div_cancel hgs32_pos.ne', mul_one]
    have hpow_ge1 : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ (31 - t) :=
      one_le_pow₀ (by norm_num)
    have hmax_le : max M0 ((gsSqQ B0 (t + 1) (by omega) * dualSqNormQ B0 23 33 y) * M0) ≤
        ((50 : ℚ) / 37) ^ (31 - t) * M0 :=
      max_le (by nlinarith) (mul_le_mul_of_nonneg_right hratio hM0_pos.le)
    exact le_trans h1 hmax_le
  -- 1. `∀ t < 33, gsSqQ B' t ≤ 2 ^ 59`.
  have hgs_2p59 : ∀ t (ht : t < 33), gsSqQ B' t ht ≤ (2 : ℚ) ^ 59 := by
    intro t ht
    by_cases hlt23 : t < 23
    · rw [hout t ht (Or.inl hlt23)]
      exact le_trans (hgs0 t ht) (by norm_num)
    · by_cases hlt32 : t < 32
      · have h1 := hmid_pow t ht (by omega) hlt32
        have hpow_le : ((50 : ℚ) / 37) ^ (31 - t) ≤ ((50 : ℚ) / 37) ^ 8 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc gsSqQ B' t ht ≤ ((50 : ℚ) / 37) ^ (31 - t) * M0 := h1
          _ ≤ ((50 : ℚ) / 37) ^ 8 * M0 := mul_le_mul_of_nonneg_right hpow_le hM0_pos.le
          _ ≤ (2 : ℚ) ^ 59 := by norm_num [M0]
      · have heq : t = 32 := by omega
        subst heq
        exact le_trans hlast (by norm_num [M0])
  -- 2. `∀ m ≤ 31, (bD (gramMat B') m : ℚ) ≤ 2 ^ 1723`.
  have hbD_31 : ∀ m (hm : m ≤ 31), (bD (gramMat B') m : ℚ) ≤ (2 : ℚ) ^ 1723 := by
    let f : ℕ → ℚ := fun t => if t < 23 then M0 else ((50 : ℚ) / 37) ^ (31 - t) * M0
    have hf_ge1 : ∀ t, (1 : ℚ) ≤ f t := by
      intro t; simp only [f]; split_ifs
      · norm_num [M0]
      · have h1 : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ (31 - t) := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℚ) ≤ M0 := by norm_num [M0]
        nlinarith
    have hprod31_le : ∏ t ∈ Finset.range 31, f t ≤ (2 : ℚ) ^ 1723 := by
      have hsplit : ∏ t ∈ Finset.range 31, f t =
          (∏ t ∈ Finset.range 23, f t) * (∏ t ∈ Finset.Ico 23 31, f t) :=
        (Finset.prod_range_mul_prod_Ico f (by omega : 23 ≤ 31)).symm
      have hp1 : ∏ t ∈ Finset.range 23, f t = M0 ^ 23 := by
        calc ∏ t ∈ Finset.range 23, f t
            = ∏ _t ∈ Finset.range 23, M0 :=
              Finset.prod_congr rfl fun t ht => if_pos (Finset.mem_range.mp ht)
          _ = M0 ^ 23 := by simp
      have hp2 : ∏ t ∈ Finset.Ico 23 31, f t = ((50 : ℚ) / 37) ^ 36 * M0 ^ 8 := by
        have hico : Finset.Ico 23 31 = {23, 24, 25, 26, 27, 28, 29, 30} := by decide
        rw [hico, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_insert (by decide), Finset.prod_insert (by decide),
            Finset.prod_insert (by decide), Finset.prod_singleton]
        simp only [f]
        repeat rw [if_neg (by decide)]
        ring
      rw [hsplit, hp1, hp2]
      have h31 : (33 : ℚ) ^ 31 * ((50 : ℚ) / 37) ^ 36 ≤ (2 : ℚ) ^ 173 := by norm_num
      have hM31 : M0 ^ 23 * (((50 : ℚ) / 37) ^ 36 * M0 ^ 8) =
          ((33 : ℚ) ^ 31 * ((50 : ℚ) / 37) ^ 36) * (2 : ℚ) ^ 1550 := by
        have hpow : M0 ^ 23 * M0 ^ 8 = (33 : ℚ) ^ 31 * (2 : ℚ) ^ 1550 := by
          rw [← pow_add, show 23 + 8 = 31 by rfl]
          simp only [M0, mul_pow, ← pow_mul]
        calc M0 ^ 23 * (((50 : ℚ) / 37) ^ 36 * M0 ^ 8)
            = (M0 ^ 23 * M0 ^ 8) * ((50 : ℚ) / 37) ^ 36 := by ring
          _ = ((33 : ℚ) ^ 31 * (2 : ℚ) ^ 1550) * ((50 : ℚ) / 37) ^ 36 := by rw [hpow]
          _ = ((33 : ℚ) ^ 31 * ((50 : ℚ) / 37) ^ 36) * (2 : ℚ) ^ 1550 :=
              mul_right_comm ((33 : ℚ) ^ 31) ((2 : ℚ) ^ 1550) (((50 : ℚ) / 37) ^ 36)
      rw [hM31]
      calc ((33 : ℚ) ^ 31 * ((50 : ℚ) / 37) ^ 36) * (2 : ℚ) ^ 1550
          ≤ (2 : ℚ) ^ 173 * (2 : ℚ) ^ 1550 :=
            mul_le_mul_of_nonneg_right h31 (pow_nonneg (by norm_num) 1550)
        _ = (2 : ℚ) ^ 1723 := by rw [← pow_add]
    intro m hm
    rw [bD_eq_prod_gsSqQ B' hdet' (by omega : m ≤ 33)]
    have hle_m : ∏ l : Fin m, gsSqQ B' l.val (by omega) ≤ ∏ t ∈ Finset.range m, f t := by
      rw [← Fin.prod_univ_eq_prod_range f m]
      refine prod_le_prod_q Finset.univ (fun l : Fin m => gsSqQ B' l.val (by omega)) (fun l : Fin m => f l.val)
        (fun l _ => (bStar_props B' hdet' l.val (by omega)).2.1.le) fun l _ => ?_
      simp only [f]
      by_cases hlt23 : l.val < 23
      · rw [if_pos hlt23, hout l.val (by omega) (Or.inl hlt23)]
        exact hgs0 l.val (by omega)
      · rw [if_neg hlt23]
        exact hmid_pow l.val (by omega) (by omega) (by omega)
    have hm_le_31 : ∏ t ∈ Finset.range m, f t ≤ ∏ t ∈ Finset.range 31, f t := by
      have hsplit := Finset.prod_range_mul_prod_Ico f hm
      rw [← hsplit]
      have hge1 : 1 ≤ ∏ t ∈ Finset.Ico m 31, f t :=
        one_le_prod_q (Finset.Ico m 31) f fun t _ => hf_ge1 t
      have hnn : 0 ≤ ∏ t ∈ Finset.range m, f t :=
        Finset.prod_nonneg fun t _ => le_trans zero_le_one (hf_ge1 t)
      nlinarith
    exact le_trans (le_trans hle_m hm_le_31) hprod31_le
  -- 3 & 4. `bD B' 33 = bD B0 33 ≤ M0 ^ 33 ≤ 2 ^ 1817` and `bD B' 32 ≤ bD B0 32 ≤ M0 ^ 32 ≤ 2 ^ 1770`.
  have hbD33_eq : (bD (gramMat B') 33 : ℚ) = (bD (gramMat B0) 33 : ℚ) := by
    rw [bD_eq_prod_gsSqQ B' hdet' (le_refl 33), bD_eq_prod_gsSqQ B0 hdet0 (le_refl 33)]
    exact hprod
  have hbD33_le : (bD (gramMat B') 33 : ℚ) ≤ (2 : ℚ) ^ 1817 := by
    rw [hbD33_eq]
    have hM33 : M0 ^ 33 ≤ (2 : ℚ) ^ 1817 := by
      have h33 : (33 : ℚ) ^ 33 ≤ (2 : ℚ) ^ 167 := by norm_num
      have heq : M0 ^ 33 = (33 : ℚ) ^ 33 * (2 : ℚ) ^ 1650 := by
        simp only [M0, mul_pow, ← pow_mul]
      rw [heq]
      calc (33 : ℚ) ^ 33 * (2 : ℚ) ^ 1650
          ≤ (2 : ℚ) ^ 167 * (2 : ℚ) ^ 1650 :=
            mul_le_mul_of_nonneg_right h33 (pow_nonneg (by norm_num) 1650)
        _ = (2 : ℚ) ^ 1817 := by rw [← pow_add]
    exact le_trans (bD_le_pow B0 hdet0 hM0_pos.le hgs0 (le_refl 33)) hM33
  have hbD32_le : (bD (gramMat B') 32 : ℚ) ≤ (2 : ℚ) ^ 1770 := by
    have hfac' : (bD (gramMat B') 33 : ℚ) = (bD (gramMat B') 32 : ℚ) * gsSqQ B' 32 (by omega) := by
      rw [bD_eq_prod_gsSqQ B' hdet' (le_refl 33), bD_eq_prod_gsSqQ B' hdet' (by omega : 32 ≤ 33),
          Fin.prod_univ_castSucc]
      rfl
    have hfac0 : (bD (gramMat B0) 33 : ℚ) = (bD (gramMat B0) 32 : ℚ) * gsSqQ B0 32 (by omega) := by
      rw [bD_eq_prod_gsSqQ B0 hdet0 (le_refl 33), bD_eq_prod_gsSqQ B0 hdet0 (by omega : 32 ≤ 33),
          Fin.prod_univ_castSucc]
      rfl
    have hbD32'_nn : 0 ≤ (bD (gramMat B') 32 : ℚ) := by
      rw [bD_eq_prod_gsSqQ B' hdet' (by omega : 32 ≤ 33)]
      exact Finset.prod_nonneg fun l _ => (bStar_props B' hdet' l.val (by omega)).2.1.le
    have hle0 : (bD (gramMat B') 32 : ℚ) ≤ (bD (gramMat B0) 32 : ℚ) := by
      have heq : (bD (gramMat B') 32 : ℚ) * gsSqQ B' 32 (by omega) =
          (bD (gramMat B0) 32 : ℚ) * gsSqQ B0 32 (by omega) := by
        rw [← hfac', ← hfac0, hbD33_eq]
      nlinarith
    have hM32 : M0 ^ 32 ≤ (2 : ℚ) ^ 1770 := by
      have h32 : (33 : ℚ) ^ 32 ≤ (2 : ℚ) ^ 170 := by norm_num
      have heq : M0 ^ 32 = (33 : ℚ) ^ 32 * (2 : ℚ) ^ 1600 := by
        simp only [M0, mul_pow, ← pow_mul]
      rw [heq]
      calc (33 : ℚ) ^ 32 * (2 : ℚ) ^ 1600
          ≤ (2 : ℚ) ^ 170 * (2 : ℚ) ^ 1600 :=
            mul_le_mul_of_nonneg_right h32 (pow_nonneg (by norm_num) 1600)
        _ = (2 : ℚ) ^ 1770 := by rw [← pow_add]
    exact le_trans hle0 (le_trans (bD_le_pow B0 hdet0 hM0_pos.le hgs0 (by omega : 32 ≤ 33)) hM32)
  exact ⟨hgs_2p59, hbD_31, hbD32_le, hbD33_le⟩

end DualEuclidGSBounds

section MuDirectBounds

variable {k : ℕ}

/-- Direct `gsMuQ` bound for `l < a` under any window-unimodular transform `B' = rowTr B0 U`
(`IsWindowUnimodular k a c U`): if `|gsMuQ B0 t l| ≤ 1 / 2` for all `t > l`, then
`|gsMuQ B' i l| ≤ ∑ t, |(U t i : ℚ)|` for every `i ≥ a` (in particular, `M_mu` is
controlled directly by the L1 norm of column `i` of `U`, with zero dependence on `bD`!). -/
theorem gsMuQ_rowTr_lt_le (B0 : Fin k → Fin k → ℤ) (hdet0 : (Matrix.of B0).det ≠ 0)
    {a c : ℕ} (hc : c ≤ k)
    {U : Matrix (Fin k) (Fin k) ℤ} (hU : IsWindowUnimodular k a c U)
    {i l : ℕ} (hil : l < a) (hai : a ≤ i) (hik : i < k)
    (hmu0 : ∀ t (ht : t < k), l < t → |gsMuQ B0 t l ht (by omega)| ≤ (1 : ℚ) / 2) :
    |gsMuQ (rowTr B0 U) i l hik (by omega)| ≤
      ∑ t : Fin k, |(U t ⟨i, hik⟩ : ℚ)| := by
  let B' := rowTr B0 U
  have hlk : l < k := by omega
  have hpre : ∀ r (hr : r < a), B' ⟨r, by omega⟩ = B0 ⟨r, by omega⟩ := by
    intro r hr
    funext col
    simp only [B', rowTr]
    rw [Finset.sum_eq_single ⟨r, by omega⟩]
    · have h1 := hU.id_outside ⟨r, by omega⟩ (by dsimp; omega) ⟨r, by omega⟩
      simp at h1; rw [h1, one_mul]
    · intro t _ ht
      have h1 := hU.id_outside ⟨r, by omega⟩ (by dsimp; omega) t
      rw [if_neg ht] at h1; rw [h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hbStar_l : bStar B' l hlk = bStar B0 l hlk :=
    bStar_eq_of_prefix_eq B0 B' (by omega) hpre l hil
  have hgs_pos : 0 < gsSqQ B0 l hlk := (bStar_props B0 hdet0 l hlk).2.1
  have hrow_bStar : ∀ t : Fin k, t.val ≤ l →
      gsDot (fun col => (B0 t col : ℚ)) (bStar B0 l hlk) =
        if t.val = l then gsSqQ B0 l hlk else 0 := by
    intro t htl
    unfold gsDot
    have hexp := fun col => row_expand B0 t.isLt col
    have hlin := lin_dot B0 hdet0 (Finset.range (t.val + 1)) {l}
      (fun m hm => by have := Finset.mem_range.mp hm; omega)
      (fun m hm => by simp at hm; subst hm; exact hlk)
      (fun m => uN B0 m t.val) (fun _ => 1)
    have he1 : ∑ col : Fin k, (B0 t col : ℚ) * bStar B0 l hlk col =
        ∑ col : Fin k, (∑ m ∈ Finset.range (t.val + 1), uN B0 m t.val * bsN B0 m col) *
          (∑ m ∈ ({l} : Finset ℕ), (1 : ℚ) * bsN B0 m col) := by
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [hexp col, Finset.sum_singleton, one_mul, bsN_eq B0 hlk col]
    rw [he1, hlin, eval_diag]
    by_cases heq : t.val = l
    · rw [if_pos heq]
      have hinter : Finset.range (t.val + 1) ∩ {l} = {l} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · intro h; subst h; exact ⟨by omega, rfl⟩
      rw [hinter, Finset.sum_singleton]
      simp [uN, heq, gsSqQ_eq_gsSqN B0 hlk]
    · rw [if_neg heq]
      have hinter : Finset.range (t.val + 1) ∩ {l} = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨h1, rfl⟩; omega
      rw [hinter, Finset.sum_empty]
  have hmu_eq : gsMuQ B' i l hik hlk =
      ∑ t : Fin k, (U t ⟨i, hik⟩ : ℚ) *
        (gsDot (fun col => (B0 t col : ℚ)) (bStar B0 l hlk) / gsSqQ B0 l hlk) := by
    unfold gsMuQ
    rw [hbStar_l]
    have hdot : gsDot (fun col => (B' ⟨i, hik⟩ col : ℚ)) (bStar B0 l hlk) =
        ∑ t : Fin k, (U t ⟨i, hik⟩ : ℚ) * gsDot (fun col => (B0 t col : ℚ)) (bStar B0 l hlk) := by
      unfold gsDot
      calc ∑ col : Fin k, (B' ⟨i, hik⟩ col : ℚ) * bStar B0 l hlk col
          = ∑ col : Fin k, ∑ t : Fin k, (U t ⟨i, hik⟩ : ℚ) * ((B0 t col : ℚ) * bStar B0 l hlk col) := by
            refine Finset.sum_congr rfl fun col _ => ?_
            simp only [B', rowTr, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ t : Fin k, (U t ⟨i, hik⟩ : ℚ) * (∑ col : Fin k, (B0 t col : ℚ) * bStar B0 l hlk col) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
    rw [hdot, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold gsSqQ
    ring
  rw [hmu_eq]
  calc |∑ t : Fin k, (U t ⟨i, hik⟩ : ℚ) *
          (gsDot (fun col => (B0 t col : ℚ)) (bStar B0 l hlk) / gsSqQ B0 l hlk)|
      ≤ ∑ t : Fin k, |(U t ⟨i, hik⟩ : ℚ) *
          (gsDot (fun col => (B0 t col : ℚ)) (bStar B0 l hlk) / gsSqQ B0 l hlk)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t : Fin k, |(U t ⟨i, hik⟩ : ℚ)| := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [abs_mul]
        have hcoef : |gsDot (fun col => (B0 t col : ℚ)) (bStar B0 l hlk) / gsSqQ B0 l hlk| ≤ 1 := by
          by_cases hlt : l < t.val
          · have h1 := hmu0 t.val t.isLt hlt
            have heq : gsDot (fun col => (B0 t col : ℚ)) (bStar B0 l hlk) / gsSqQ B0 l hlk =
                gsMuQ B0 t.val l t.isLt hlk := rfl
            rw [heq]; linarith
          · rw [hrow_bStar t (by omega)]
            split_ifs
            · rw [div_self hgs_pos.ne', abs_one]
            · rw [zero_div, abs_zero]; norm_num
        nlinarith [abs_nonneg (U t ⟨i, hik⟩ : ℚ)]

/-- Direct `SrRowDirectCert` witness for any row `i ≤ 32` whose initial Gram–Schmidt
coefficients satisfy `|gsMuQ B i l| ≤ 1000` for all `l < i` (in particular, post-Euclid rows
with `M_mu ≤ 330`). -/
theorem srRowDirectCert_of_mu_le_1000 (B : Fin k → Fin k → ℤ)
    {i : ℕ} (hi32 : i ≤ 32) (hik : i < k)
    (hmu : ∀ l (hl : l < i), |gsMuQ B i l hik (by omega)| ≤ 1000) :
    SrRowDirectCert B i hik := by
  refine ⟨1000, by norm_num, hmu, ?_, ?_⟩
  · have hp : ((3 : ℚ) / 2) ^ i ≤ ((3 : ℚ) / 2) ^ 32 :=
      pow_le_pow_right₀ (by norm_num) hi32
    calc ((3 : ℚ) / 2) ^ i * (1000 + 1 / 2)
        ≤ ((3 : ℚ) / 2) ^ 32 * (1000 + 1 / 2) := by nlinarith
      _ < (2 : ℚ) ^ 60 := by norm_num
  · have hp : ((3 : ℚ) / 2) ^ i ≤ ((3 : ℚ) / 2) ^ 32 :=
      pow_le_pow_right₀ (by norm_num) hi32
    have hq : ((3 : ℚ) / 2) ^ i * (1000 + 1 / 2) ≤ ((3 : ℚ) / 2) ^ 32 * (1000 + 1 / 2) := by
      nlinarith
    have hq2 : (((3 : ℚ) / 2) ^ i * (1000 + 1 / 2)) ^ 2 ≤
        (((3 : ℚ) / 2) ^ 32 * (1000 + 1 / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hq 2
    have hiQ : (i : ℚ) ≤ 32 := by exact_mod_cast hi32
    have hprod : (i : ℚ) * (((3 : ℚ) / 2) ^ i * (1000 + 1 / 2)) ^ 2 ≤
        32 * (((3 : ℚ) / 2) ^ 32 * (1000 + 1 / 2)) ^ 2 :=
      mul_le_mul hiQ hq2 (sq_nonneg _) (by norm_num)
    calc (2 : ℚ) ^ 59 * (1 + (i : ℚ) * (((3 : ℚ) / 2) ^ i * (1000 + 1 / 2)) ^ 2)
        ≤ (2 : ℚ) ^ 59 * (1 + 32 * (((3 : ℚ) / 2) ^ 32 * (1000 + 1 / 2)) ^ 2) := by nlinarith
      _ ≤ (2 : ℚ) ^ 122 := by norm_num

end MuDirectBounds

section CycleCaps

/-- Concrete `cBlllBareiss k 30 ≤ 31 * 10 ^ 9` for all `k ≤ 33`. -/
theorem cBlllBareiss_le_31e9 {k : ℕ} (hk33 : k ≤ 33) :
    cBlllBareiss k 30 ≤ 31 * 10 ^ 9 := by
  interval_cases k <;> decide

/-- Concrete `cSrRow k 30 ≤ 11 * 10 ^ 11` for all `k ≤ 33`. -/
theorem cSrRow_le_11e11 {k : ℕ} (hk33 : k ≤ 33) :
    cSrRow k 30 ≤ 11 * 10 ^ 11 := by
  interval_cases k <;> decide

/-- Concrete `cBlockLLL k 30 ≤ 45 * 10 ^ 17` for all `k ≤ 33`. -/
theorem cBlockLLL_le_45e17 {k : ℕ} (hk33 : k ≤ 33) :
    cBlockLLL k 30 ≤ 45 * 10 ^ 17 := by
  interval_cases k <;> decide

end CycleCaps

end HermiteSVP.AepsScheduleBounds
