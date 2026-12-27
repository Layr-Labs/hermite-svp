import Submission.EuclidBridge

/-!
# Gram–Schmidt Squared-Norm Bounds Across Adjacent 2×2 Euclid Insertion Steps

Pure-math companion to `EuclidAsm.lean` and `AepsBounds.lean` (zero edits to `LLLBounds.lean`
or `EuclidAsm.lean`). Establishes the exact non-compounding `gsSqQ` bounds across adjacent
2×2 window-unimodular row operations (`primal_euclid_insert` and `dual_euclid_insert`):

1. `gsSqQ_rowTr_outside_lt` / `gsSqQ_rowTr_outside_ge`: `gsSqQ (rowTr B U) t = gsSqQ B t`
   for every `t ∉ [p, q)` when `IsWindowUnimodular k p q U`.
2. `gsSqQ_rowTr_adj2_mul`: for `IsWindowUnimodular k j (j + 2) U`,
   `gsSqQ (rowTr B U) j * gsSqQ (rowTr B U) (j + 1) = gsSqQ B j * gsSqQ B (j + 1)`.
3. `gsSqQ_lower_of_window_combo`: if `B'` agrees with `B0` on rows `< p` and row `p` of `B'`
   is a nonzero integer combination of rows `p .. c - 1` of `B0`, then
   `∃ m ∈ [p, c), gsSqQ B0 m ≤ gsSqQ B' p`.
4. `gsSqQ_primal_adj2_step`: combines (2), (3), and a Lovász ratio bound on `[a, c)` to bound
   `gsSqQ B' (j - 1)` and `gsSqQ B' j` after a primal Euclid step on `{j - 1, j}`.
5. `gsSqQ_dual_lower_of_pairing` & `gsSqQ_dual_adj2_step`: Cauchy–Schwarz against
   `dualVec B0 a c y / g` gives `1 ≤ (dualSqNormQ B0 a c y / g^2) * gsSqQ B' (j + 1)`
   and `gsSqQ B' j ≤ (gsSqQ B0 (j + 1) * dualSqNormQ B0 a c y / g^2) * gsSqQ B j`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.EuclidGS

open HermiteSVP.Gen HermiteSVP.DualBareiss HermiteSVP.DualBlockNorm
open HermiteSVP.EuclidInsert HermiteSVP.EuclidBridge HermiteSVP.Compose

section Helpers

variable {k : ℕ}

theorem gsSqQ_eq_gsSqN (B : Fin k → Fin k → ℤ) {j : ℕ} (hj : j < k) :
    gsSqQ B j hj = gsSqN B j := by
  simp [gsSqN, hj]

theorem isWindowUnimodular_mono {p q p' q' : ℕ} {U : Matrix (Fin k) (Fin k) ℤ}
    (hU : IsWindowUnimodular k p q U) (hp : p' ≤ p) (hq : q ≤ q') :
    IsWindowUnimodular k p' q' U where
  id_outside := fun j hj =>
    hU.id_outside j (fun h => hj ⟨le_trans hp h.1, lt_of_lt_of_le h.2 hq⟩)
  zero_below := fun j _ hj2 i hi => by
    by_cases hj : p ≤ j.val ∧ j.val < q
    · exact hU.zero_below j hj.1 hj.2 i (le_trans hq hi)
    · rw [hU.id_outside j hj i]
      exact if_neg (fun heq => by subst heq; omega)
  det_abs_one := hU.det_abs_one

/-- `gsSqQ` is unchanged at indices `t < p` under a window-unimodular transform on `[p, q)`. -/
theorem gsSqQ_rowTr_outside_lt (B : Fin k → Fin k → ℤ) {p q t : ℕ}
    {U : Matrix (Fin k) (Fin k) ℤ} (hU : IsWindowUnimodular k p q U)
    (ht : t < k) (htp : t < p) :
    gsSqQ (rowTr B U) t ht = gsSqQ B t ht := by
  simp only [gsSqQ, gsDot, bStar_rowTr_lt B hU t ht htp]

/-- Product of `gsSqN` over `[p, q)` is invariant under `IsWindowUnimodular k p q U`. -/
theorem prod_gsSqN_rowTr_eq (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {p q : ℕ} (hpq : p ≤ q) (hq : q ≤ k)
    {U : Matrix (Fin k) (Fin k) ℤ} (hU : IsWindowUnimodular k p q U) :
    ∏ j ∈ Finset.Ico p q, gsSqN (rowTr B U) j = ∏ j ∈ Finset.Ico p q, gsSqN B j := by
  have h1 := windowDet_rowTr_sq B hdet hU hpq hq
  have h2 := prod_gsSqN_eq_windowDet_sq B hdet hpq hq
  have h3 : windowDet ((Matrix.of B)ᵀ * U) p q (hpq.trans hq) hq =
      windowDet (Matrix.of B)ᵀ p q (hpq.trans hq) hq :=
    UnimodularOnWindow.windowDet_eq ⟨U, hU, rfl⟩ (hpq.trans hq) hq
  have hR : (((∏ j ∈ Finset.Ico p q, gsSqN (rowTr B U) j : ℚ)) : ℝ) =
      (((∏ j ∈ Finset.Ico p q, gsSqN B j : ℚ)) : ℝ) := by
    rw [← h1, h3, h2]
  exact Rat.cast_injective hR

/-- `gsSqQ` is unchanged at indices `q ≤ t` under a window-unimodular transform on `[p, q)`. -/
theorem gsSqQ_rowTr_outside_ge (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {p q t : ℕ} {U : Matrix (Fin k) (Fin k) ℤ} (hU : IsWindowUnimodular k p q U)
    (ht : t < k) (hqt : q ≤ t) :
    gsSqQ (rowTr B U) t ht = gsSqQ B t ht := by
  have hU0 : IsWindowUnimodular k 0 t U := isWindowUnimodular_mono hU (Nat.zero_le p) hqt
  have hU1 : IsWindowUnimodular k 0 (t + 1) U := isWindowUnimodular_mono hU (Nat.zero_le p) (by omega)
  have hp0 := prod_gsSqN_rowTr_eq B hdet (Nat.zero_le t) (by omega) hU0
  have hp1 := prod_gsSqN_rowTr_eq B hdet (Nat.zero_le (t + 1)) (by omega) hU1
  rw [Finset.prod_Ico_succ_top (Nat.zero_le t), Finset.prod_Ico_succ_top (Nat.zero_le t), hp0] at hp1
  have hpos : (0 : ℚ) < ∏ j ∈ Finset.Ico 0 t, gsSqN B j :=
    Finset.prod_pos fun j hj => gsSqN_pos B hdet (by have := (Finset.mem_Ico.mp hj).2; omega)
  have hmul := mul_left_cancel₀ hpos.ne' hp1
  rwa [← gsSqQ_eq_gsSqN _ ht, ← gsSqQ_eq_gsSqN _ ht] at hmul

/-- Exact 2×2 adjacent unimodular Gram–Schmidt determinant identity:
`gsSqQ (rowTr B U) j * gsSqQ (rowTr B U) (j + 1) = gsSqQ B j * gsSqQ B (j + 1)`. -/
theorem gsSqQ_rowTr_adj2_mul (B : Fin k → Fin k → ℤ) (hdet : (Matrix.of B).det ≠ 0)
    {j : ℕ} (hj1 : j + 1 < k) {U : Matrix (Fin k) (Fin k) ℤ}
    (hU : IsWindowUnimodular k j (j + 2) U) :
    gsSqQ (rowTr B U) j (by omega) * gsSqQ (rowTr B U) (j + 1) hj1 =
      gsSqQ B j (by omega) * gsSqQ B (j + 1) hj1 := by
  have hp := prod_gsSqN_rowTr_eq B hdet (by omega : j ≤ j + 2) (by omega : j + 2 ≤ k) hU
  have hIco : ∀ (f : ℕ → ℚ), ∏ t ∈ Finset.Ico j (j + 2), f t = f j * f (j + 1) := fun f => by
    rw [show j + 2 = (j + 1) + 1 by omega, Finset.prod_Ico_succ_top (by omega : j ≤ j + 1),
        Nat.Ico_succ_singleton, Finset.prod_singleton]
  rw [hIco, hIco, ← gsSqQ_eq_gsSqN _ (by omega), ← gsSqQ_eq_gsSqN _ hj1,
      ← gsSqQ_eq_gsSqN _ (by omega), ← gsSqQ_eq_gsSqN _ hj1] at hp
  exact hp

end Helpers

section PrimalBounds

variable {k : ℕ}

/-- If `B'` agrees with `B0` on rows `< p` (`det B0 ≠ 0`, `det B' ≠ 0`) and row `p` of `B'` is
a nonzero integer combination `∑_{t ∈ [p, c)} z t • B0 t`, then `gsSqQ B' p ≥ gsSqQ B0 m`
for the largest index `m ∈ [p, c)` with `z m ≠ 0`. -/
theorem gsSqQ_lower_of_window_combo (B0 B' : Fin k → Fin k → ℤ)
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    {p c : ℕ} (hpc : p < c) (hc : c ≤ k)
    (hpre : ∀ i (hi : i < p), B' ⟨i, by omega⟩ = B0 ⟨i, by omega⟩)
    (z : ℕ → ℤ)
    (hcombo : ∀ r : Fin k, (B' ⟨p, by omega⟩ r : ℚ) =
      ∑ t ∈ Finset.Ico p c, if h : t < k then (z t : ℚ) * (B0 ⟨t, h⟩ r : ℚ) else 0)
    (hnz : ∃ t ∈ Finset.Ico p c, z t ≠ 0) :
    ∃ m ∈ Finset.Ico p c, ∃ hm : m < k, gsSqQ B0 m hm ≤ gsSqQ B' p (by omega) := by
  -- Pick the largest index `m ∈ [p, c)` with `z m ≠ 0`.
  have hS_ne : ((Finset.Ico p c).filter fun t => z t ≠ 0).Nonempty := by
    obtain ⟨t, ht, hzt⟩ := hnz
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, hzt⟩⟩
  let m := ((Finset.Ico p c).filter fun t => z t ≠ 0).max' hS_ne
  have hm_mem : m ∈ (Finset.Ico p c).filter fun t => z t ≠ 0 := Finset.max'_mem _ hS_ne
  have hm_ico : m ∈ Finset.Ico p c := (Finset.mem_filter.mp hm_mem).1
  have hm_nz : z m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have hm_lt : m < k := lt_of_lt_of_le (Finset.mem_Ico.mp hm_ico).2 hc
  have hm_ge : p ≤ m := (Finset.mem_Ico.mp hm_ico).1
  have hm_max : ∀ t ∈ Finset.Ico p c, m < t → z t = 0 := by
    intro t ht hmt
    by_contra hne
    have hle : t ≤ m := Finset.le_max' _ t (Finset.mem_filter.mpr ⟨ht, hne⟩)
    omega
  refine ⟨m, hm_ico, hm_lt, ?_⟩
  -- `bStar B' l = bStar B0 l` for all `l < p`.
  have hbStar_pre : ∀ l (hl : l < p), bStar B' l (by omega) = bStar B0 l (by omega) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro hlp
      funext r
      rw [bStar, bStar]
      have hrow : ∀ cc : Fin k, (B' ⟨l, by omega⟩ cc : ℚ) = (B0 ⟨l, by omega⟩ cc : ℚ) :=
        fun cc => by rw [hpre l hlp]
      have hih : ∀ j : Fin l, bStar B' j.val (by omega) = bStar B0 j.val (by omega) :=
        fun j => ih j.val j.isLt (lt_trans j.isLt hlp)
      simp only [hrow, hih]
  -- `⟨bStar B' p, bStar B0 m⟩ = z m * gsSqQ B0 m`.
  have hdot_m : gsDot (bStar B' p (by omega)) (bStar B0 m hm_lt) =
      (z m : ℚ) * gsSqQ B0 m hm_lt := by
    have hp_orth : ∀ l (hl : l < p), gsDot (bStar B0 l (by omega)) (bStar B0 m hm_lt) = 0 := by
      intro l hlp
      have h := (bStar_props B0 hdet0 m hm_lt).1 l (by omega)
      unfold gsDot at h ⊢
      rw [Finset.sum_congr rfl fun r _ => mul_comm _ _]
      exact h
    have hbp_def : ∀ r : Fin k, bStar B' p (by omega) r =
        (B' ⟨p, by omega⟩ r : ℚ) -
          ∑ l : Fin p, (gsDot (fun cc => (B' ⟨p, by omega⟩ cc : ℚ)) (bStar B0 l.val (by omega)) /
            gsSqQ B0 l.val (by omega)) * bStar B0 l.val (by omega) r := by
      intro r
      rw [bStar]
      dsimp only
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [gsSqQ, hbStar_pre l.val l.isLt]
    have hsub_zero : gsDot (bStar B' p (by omega)) (bStar B0 m hm_lt) =
        gsDot (fun r => (B' ⟨p, by omega⟩ r : ℚ)) (bStar B0 m hm_lt) := by
      unfold gsDot
      calc ∑ r : Fin k, bStar B' p (by omega) r * bStar B0 m hm_lt r
          = ∑ r : Fin k, ((B' ⟨p, by omega⟩ r : ℚ) * bStar B0 m hm_lt r -
              ∑ l : Fin p, ((gsDot (fun cc => (B' ⟨p, by omega⟩ cc : ℚ)) (bStar B0 l.val (by omega)) /
                gsSqQ B0 l.val (by omega)) * bStar B0 l.val (by omega) r) * bStar B0 m hm_lt r) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hbp_def r, sub_mul, Finset.sum_mul]
        _ = (∑ r : Fin k, (B' ⟨p, by omega⟩ r : ℚ) * bStar B0 m hm_lt r) -
              ∑ l : Fin p, (gsDot (fun cc => (B' ⟨p, by omega⟩ cc : ℚ)) (bStar B0 l.val (by omega)) /
                gsSqQ B0 l.val (by omega)) *
                (∑ r : Fin k, bStar B0 l.val (by omega) r * bStar B0 m hm_lt r) := by
            rw [Finset.sum_sub_distrib, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r : Fin k, (B' ⟨p, by omega⟩ r : ℚ) * bStar B0 m hm_lt r := by
            have h0 : ∑ l : Fin p, (gsDot (fun cc => (B' ⟨p, by omega⟩ cc : ℚ)) (bStar B0 l.val (by omega)) /
                gsSqQ B0 l.val (by omega)) *
                (∑ r : Fin k, bStar B0 l.val (by omega) r * bStar B0 m hm_lt r) = 0 :=
              Finset.sum_eq_zero fun l _ => by
                change _ * gsDot (bStar B0 l.val (by omega)) (bStar B0 m hm_lt) = 0
                rw [hp_orth l.val l.isLt, mul_zero]
            rw [h0, sub_zero]
    rw [hsub_zero]
    unfold gsDot
    have hrew : ∑ r : Fin k, (B' ⟨p, by omega⟩ r : ℚ) * bStar B0 m hm_lt r =
        ∑ t ∈ Finset.Ico p c,
          if h : t < k then (z t : ℚ) * (∑ r : Fin k, (B0 ⟨t, h⟩ r : ℚ) * bStar B0 m hm_lt r) else 0 := by
      calc ∑ r : Fin k, (B' ⟨p, by omega⟩ r : ℚ) * bStar B0 m hm_lt r
          = ∑ r : Fin k, (∑ t ∈ Finset.Ico p c,
              if h : t < k then (z t : ℚ) * (B0 ⟨t, h⟩ r : ℚ) else 0) * bStar B0 m hm_lt r :=
            Finset.sum_congr rfl fun r _ => by rw [hcombo r]
        _ = ∑ r : Fin k, ∑ t ∈ Finset.Ico p c,
              if h : t < k then (z t : ℚ) * ((B0 ⟨t, h⟩ r : ℚ) * bStar B0 m hm_lt r) else 0 :=
            Finset.sum_congr rfl fun r _ => by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun t _ => ?_
              split_ifs <;> ring
        _ = ∑ t ∈ Finset.Ico p c,
              if h : t < k then (z t : ℚ) * (∑ r : Fin k, (B0 ⟨t, h⟩ r : ℚ) * bStar B0 m hm_lt r) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            split_ifs
            · rw [Finset.mul_sum]
            · simp
    rw [hrew, Finset.sum_eq_single m]
    · -- `t = m`: `⟨B0 m, bStar B0 m⟩ = gsSqQ B0 m`
      rw [dite_eq_left hm_lt]
      congr 1
      have hexp := fun r => row_expand B0 hm_lt r
      have hlin := lin_dot B0 hdet0 (Finset.range (m + 1)) {m}
        (fun l hl => by have := Finset.mem_range.mp hl; omega)
        (fun l hl => by simp at hl; subst hl; exact hm_lt)
        (fun l => uN B0 l m) (fun _ => 1)
      have he1 : ∑ r : Fin k, (B0 ⟨m, hm_lt⟩ r : ℚ) * bStar B0 m hm_lt r =
          ∑ r : Fin k, (∑ l ∈ Finset.range (m + 1), uN B0 l m * bsN B0 l r) *
            (∑ l ∈ ({m} : Finset ℕ), (1 : ℚ) * bsN B0 l r) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hexp r, Finset.sum_singleton, one_mul, bsN_eq B0 hm_lt r]
      rw [he1, hlin, eval_diag]
      have hinter : Finset.range (m + 1) ∩ {m} = {m} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · intro h; subst h; exact ⟨Nat.lt_succ_self m, rfl⟩
      rw [hinter, Finset.sum_singleton]
      simp [uN, gsSqQ_eq_gsSqN B0 hm_lt]
    · intro t ht htm
      have ht_lt : t < k := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hc
      rw [dite_eq_left ht_lt]
      by_cases hlt : t < m
      · have hexp := fun r => row_expand B0 ht_lt r
        have hlin := lin_dot B0 hdet0 (Finset.range (t + 1)) {m}
          (fun l hl => by have := Finset.mem_range.mp hl; omega)
          (fun l hl => by simp at hl; subst hl; exact hm_lt)
          (fun l => uN B0 l t) (fun _ => 1)
        have he1 : ∑ r : Fin k, (B0 ⟨t, ht_lt⟩ r : ℚ) * bStar B0 m hm_lt r =
            ∑ r : Fin k, (∑ l ∈ Finset.range (t + 1), uN B0 l t * bsN B0 l r) *
              (∑ l ∈ ({m} : Finset ℕ), (1 : ℚ) * bsN B0 l r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hexp r, Finset.sum_singleton, one_mul, bsN_eq B0 hm_lt r]
        rw [he1, hlin, eval_diag]
        have hinter : Finset.range (t + 1) ∩ {m} = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_singleton,
            Finset.notMem_empty, iff_false]
          rintro ⟨h1, rfl⟩; omega
        rw [hinter, Finset.sum_empty, mul_zero]
      · rw [hm_max t ht (by omega), Int.cast_zero, zero_mul]
    · intro h; exact absurd hm_ico h
  -- Cauchy–Schwarz: `(z m * gsSqQ B0 m)^2 ≤ gsSqQ B' p * gsSqQ B0 m`.
  have hCS : (gsDot (bStar B' p (by omega)) (bStar B0 m hm_lt)) ^ 2 ≤
      gsSqQ B' p (by omega) * gsSqQ B0 m hm_lt := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (bStar B' p (by omega)) (bStar B0 m hm_lt)
    have hsq1 : ∑ r : Fin k, (bStar B' p (by omega) r) ^ 2 = gsSqQ B' p (by omega) :=
      Finset.sum_congr rfl fun r _ => sq _
    have hsq2 : ∑ r : Fin k, (bStar B0 m hm_lt r) ^ 2 = gsSqQ B0 m hm_lt :=
      Finset.sum_congr rfl fun r _ => sq _
    simpa only [gsDot, hsq1, hsq2] using h
  rw [hdot_m] at hCS
  have hm_pos : 0 < gsSqQ B0 m hm_lt := (bStar_props B0 hdet0 m hm_lt).2.1
  have hzm2 : (1 : ℚ) ≤ (z m : ℚ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ |z m| := Int.one_le_abs hm_nz
    have h2 : (1 : ℤ) ≤ z m ^ 2 := by nlinarith [sq_abs (z m)]
    exact_mod_cast h2
  have hstep : gsSqQ B0 m hm_lt ^ 2 ≤ gsSqQ B' p (by omega) * gsSqQ B0 m hm_lt := by
    have hsq : gsSqQ B0 m hm_lt ^ 2 ≤ ((z m : ℚ) * gsSqQ B0 m hm_lt) ^ 2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg (gsSqQ B0 m hm_lt)]
    exact le_trans hsq hCS
  nlinarith

/-- Primal upper bound from prefix combination: if `B'` agrees with `B0` on rows `< p`
and `(g : ℚ) * B' p = ∑_{t ∈ [p, c)} x t • B0 t` (`g ≠ 0`), then
`gsSqQ B' p ≤ primalSqNormQ B0 a c x`. -/
theorem gsSqQ_primal_upper_of_combo (B0 B' : Fin k → Fin k → ℤ)
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    {a p c : ℕ} (hap : a ≤ p) (hpc : p < c) (hc : c ≤ k)
    (hpre : ∀ i (hi : i < p), B' ⟨i, by omega⟩ = B0 ⟨i, by omega⟩)
    (x : ℕ → ℤ) {g : ℤ} (hg : g ≠ 0)
    (hcombo : ∀ r : Fin k, (g : ℚ) * (B' ⟨p, by omega⟩ r : ℚ) =
      ∑ t ∈ Finset.Ico p c, if h : t < k then (x t : ℚ) * (B0 ⟨t, h⟩ r : ℚ) else 0) :
    gsSqQ B' p (by omega) ≤ primalSqNormQ B0 a c x := by
  have hpk : p < k := by omega
  have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg
  have hbStar_pre : ∀ l (hl : l < p), bStar B' l (by omega) = bStar B0 l (by omega) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro hlp
      funext r
      rw [bStar, bStar]
      have hrow : ∀ cc : Fin k, (B' ⟨l, by omega⟩ cc : ℚ) = (B0 ⟨l, by omega⟩ cc : ℚ) :=
        fun cc => by rw [hpre l hlp]
      have hih : ∀ j : Fin l, bStar B' j.val (by omega) = bStar B0 j.val (by omega) :=
        fun j => ih j.val j.isLt (lt_trans j.isLt hlp)
      simp only [hrow, hih]
  let β : ℕ → ℚ := fun m => ∑ t ∈ Finset.Ico p c, ((x t : ℚ) / g) * uN B0 m t
  let zz : Fin k → ℚ := fun r => ∑ m ∈ Finset.Ico p c, (primalCoord B0 c x m / g) * bsN B0 m r
  have hdecomp : ∀ r : Fin k, (B' ⟨p, hpk⟩ r : ℚ) =
      ∑ m ∈ Finset.range p, β m * bsN B0 m r + zz r := by
    intro r
    have hdiv : (B' ⟨p, hpk⟩ r : ℚ) =
        ∑ t ∈ Finset.Ico p c, ((x t : ℚ) / g) *
          (∑ m ∈ Finset.range (t + 1), uN B0 m t * bsN B0 m r) := by
      have h1 : (B' ⟨p, hpk⟩ r : ℚ) =
          (∑ t ∈ Finset.Ico p c, if h : t < k then (x t : ℚ) * (B0 ⟨t, h⟩ r : ℚ) else 0) / g :=
        eq_div_of_mul_eq hg' (by rw [mul_comm]; exact hcombo r)
      rw [h1, Finset.sum_div]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htk : t < k := lt_of_lt_of_le (Finset.mem_Ico.mp ht).2 hc
      rw [dite_eq_left htk, row_expand B0 htk r]
      ring
    have hsplit : ∀ t ∈ Finset.Ico p c,
        ((x t : ℚ) / g) * (∑ m ∈ Finset.range (t + 1), uN B0 m t * bsN B0 m r) =
        ((x t : ℚ) / g) * (∑ m ∈ Finset.range p, uN B0 m t * bsN B0 m r) +
        ((x t : ℚ) / g) * (∑ m ∈ Finset.Ico p (t + 1), uN B0 m t * bsN B0 m r) := by
      intro t ht
      have hpt : p ≤ t + 1 := by have := (Finset.mem_Ico.mp ht).1; omega
      rw [← mul_add, Finset.sum_range_add_sum_Ico _ hpt]
    rw [hdiv, Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · calc ∑ t ∈ Finset.Ico p c, ((x t : ℚ) / g) * (∑ m ∈ Finset.range p, uN B0 m t * bsN B0 m r)
          = ∑ t ∈ Finset.Ico p c, ∑ m ∈ Finset.range p, ((x t : ℚ) / g) * (uN B0 m t * bsN B0 m r) :=
            Finset.sum_congr rfl fun t _ => Finset.mul_sum _ _ _
        _ = ∑ m ∈ Finset.range p, ∑ t ∈ Finset.Ico p c, ((x t : ℚ) / g) * (uN B0 m t * bsN B0 m r) :=
            Finset.sum_comm
        _ = ∑ m ∈ Finset.range p, β m * bsN B0 m r := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [β, Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ => by ring
    · calc ∑ t ∈ Finset.Ico p c, ((x t : ℚ) / g) * (∑ m ∈ Finset.Ico p (t + 1), uN B0 m t * bsN B0 m r)
          = ∑ t ∈ Finset.Ico p c, ∑ m ∈ Finset.Ico p (t + 1), ((x t : ℚ) / g) * (uN B0 m t * bsN B0 m r) :=
            Finset.sum_congr rfl fun t _ => Finset.mul_sum _ _ _
        _ = ∑ m ∈ Finset.Ico p c, ∑ t ∈ Finset.Ico m c, ((x t : ℚ) / g) * (uN B0 m t * bsN B0 m r) := by
            refine Finset.sum_comm' fun t m => ?_
            simp only [Finset.mem_Ico]; omega
        _ = zz r := by
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [zz, primalCoord, Finset.sum_div, Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ => by ring
  -- `gsDot (bStar B' p) (bStar B' p) = gsDot (bStar B' p) zz`
  have hdot_eq : gsSqQ B' p hpk = gsDot (bStar B' p hpk) zz := by
    have horth : ∀ m ∈ Finset.range p, gsDot (bStar B' p hpk) (bsN B0 m) = 0 := by
      intro m hm
      have hmp : m < p := Finset.mem_range.mp hm
      have hmk : m < k := by omega
      have h1 : bsN B0 m = bStar B' m hmk := by
        funext r; rw [bsN_eq B0 hmk r, hbStar_pre m hmp]
      rw [h1]
      exact (bStar_props B' hdet' p hpk).1 m hmp
    have hbp_eq : ∀ r : Fin k, bStar B' p hpk r =
        (B' ⟨p, hpk⟩ r : ℚ) -
          ∑ l : Fin p, gsMuQ B' p l.val hpk (by omega) * bStar B' l.val (by omega) r := by
      intro r; have := row_eq_bStar_sum B' hpk r; linarith
    have h1 : gsDot (bStar B' p hpk) (bStar B' p hpk) =
        gsDot (bStar B' p hpk) (fun r => (B' ⟨p, hpk⟩ r : ℚ)) := by
      unfold gsDot
      calc ∑ r : Fin k, bStar B' p hpk r * bStar B' p hpk r
          = ∑ r : Fin k, (bStar B' p hpk r * (B' ⟨p, hpk⟩ r : ℚ) -
              ∑ l : Fin p, gsMuQ B' p l.val hpk (by omega) *
                (bStar B' p hpk r * bStar B' l.val (by omega) r)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hbp_eq r, mul_sub, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun l _ => by ring
        _ = (∑ r : Fin k, bStar B' p hpk r * (B' ⟨p, hpk⟩ r : ℚ)) -
              ∑ l : Fin p, gsMuQ B' p l.val hpk (by omega) *
                (∑ r : Fin k, bStar B' p hpk r * bStar B' l.val (by omega) r) := by
            rw [Finset.sum_sub_distrib, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ r : Fin k, bStar B' p hpk r * (B' ⟨p, hpk⟩ r : ℚ) := by
            have h0 : ∑ l : Fin p, gsMuQ B' p l.val hpk (by omega) *
                (∑ r : Fin k, bStar B' p hpk r * bStar B' l.val (by omega) r) = 0 :=
              Finset.sum_eq_zero fun l _ => by
                change _ * gsDot (bStar B' p hpk) (bStar B' l.val (by omega)) = 0
                rw [(bStar_props B' hdet' p hpk).1 l.val l.isLt, mul_zero]
            rw [h0, sub_zero]
    change gsDot (bStar B' p hpk) (bStar B' p hpk) = _
    rw [h1]
    unfold gsDot
    calc ∑ r : Fin k, bStar B' p hpk r * (B' ⟨p, hpk⟩ r : ℚ)
        = ∑ r : Fin k, (∑ m ∈ Finset.range p, β m * (bStar B' p hpk r * bsN B0 m r)) +
            ∑ r : Fin k, bStar B' p hpk r * zz r := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hdecomp r, mul_add, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun m _ => by ring
      _ = (∑ m ∈ Finset.range p, β m * (∑ r : Fin k, bStar B' p hpk r * bsN B0 m r)) +
            ∑ r : Fin k, bStar B' p hpk r * zz r := by
          rw [Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ r : Fin k, bStar B' p hpk r * zz r := by
          have h0 : ∑ m ∈ Finset.range p, β m * (∑ r : Fin k, bStar B' p hpk r * bsN B0 m r) = 0 :=
            Finset.sum_eq_zero fun m hm => by
              change _ * gsDot (bStar B' p hpk) (bsN B0 m) = 0
              rw [horth m hm, mul_zero]
          rw [h0, zero_add]
  have hCS : (gsDot (bStar B' p hpk) zz) ^ 2 ≤ gsSqQ B' p hpk * (∑ r : Fin k, zz r ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (bStar B' p hpk) zz
    have hsq1 : ∑ r : Fin k, (bStar B' p hpk r) ^ 2 = gsSqQ B' p hpk :=
      Finset.sum_congr rfl fun r _ => sq _
    simpa only [gsDot, hsq1] using h
  rw [← hdot_eq] at hCS
  have hpos : 0 < gsSqQ B' p hpk := (bStar_props B' hdet' p hpk).2.1
  have hle_zz : gsSqQ B' p hpk ≤ ∑ r : Fin k, zz r ^ 2 := by nlinarith
  have hzz_sq : ∑ r : Fin k, zz r ^ 2 = primalSqNormQ B0 p c x / (g : ℚ) ^ 2 := by
    have hlin := lin_dot B0 hdet0 (Finset.Ico p c) (Finset.Ico p c)
      (fun m hm => lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hc)
      (fun m hm => lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hc)
      (fun m => primalCoord B0 c x m / g) (fun m => primalCoord B0 c x m / g)
    have hsq_eq : ∑ r : Fin k, zz r ^ 2 = ∑ r : Fin k, zz r * zz r :=
      Finset.sum_congr rfl fun r _ => sq _
    rw [hsq_eq, hlin, eval_diag, Finset.inter_self]
    unfold primalSqNormQ
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => by ring
  have hg2 : (1 : ℚ) ≤ (g : ℚ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ |g| := Int.one_le_abs hg
    have h2 : (1 : ℤ) ≤ g ^ 2 := by nlinarith [sq_abs g]
    exact_mod_cast h2
  have hpr_nn : 0 ≤ primalSqNormQ B0 p c x := primalSqNormQ_nonneg B0 hdet0 hc x
  have hsub : primalSqNormQ B0 p c x ≤ primalSqNormQ B0 a c x := by
    unfold primalSqNormQ
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; omega
    · intro m hm _
      exact mul_nonneg (gsSqN_pos B0 hdet0 (lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hc)).le (sq_nonneg _)
  calc gsSqQ B' p hpk ≤ ∑ r : Fin k, zz r ^ 2 := hle_zz
    _ = primalSqNormQ B0 p c x / (g : ℚ) ^ 2 := hzz_sq
    _ ≤ primalSqNormQ B0 p c x := div_le_self hpr_nn hg2
    _ ≤ primalSqNormQ B0 a c x := hsub

/-- Primal 2×2 adjacent unimodular step bound: given `gsSqQ B0 (j - 1) ≤ R * gsSqQ B' (j - 1)`,
the finalized row `j` satisfies `gsSqQ B' j ≤ R * gsSqQ B j`. -/
theorem gsSqQ_primal_adj2_step (B0 B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0)
    {j : ℕ} (hj : 1 ≤ j) (hjk : j < k)
    {U : Matrix (Fin k) (Fin k) ℤ} (hU : IsWindowUnimodular k (j - 1) (j + 1) U)
    (hBj1 : gsSqQ B (j - 1) (by omega) = gsSqQ B0 (j - 1) (by omega))
    {R : ℚ}
    (hlow : gsSqQ B0 (j - 1) (by omega) ≤ R * gsSqQ (rowTr B U) (j - 1) (by omega)) :
    gsSqQ (rowTr B U) j hjk ≤ R * gsSqQ B j hjk := by
  have hU' : IsWindowUnimodular k (j - 1) ((j - 1) + 2) U := by
    rwa [show (j - 1) + 2 = j + 1 by omega]
  have hmul := gsSqQ_rowTr_adj2_mul B hdet (j := j - 1) (by omega) hU'
  have hpos_j1 : 0 < gsSqQ (rowTr B U) (j - 1) (by omega) :=
    (bStar_props (rowTr B U) (det_rowTr_ne B hU hdet) (j - 1) (by omega)).2.1
  have hpos_j : 0 < gsSqQ B j hjk := (bStar_props B hdet j hjk).2.1
  have hsub : (j - 1) + 1 = j := by omega
  have hmul' : gsSqQ (rowTr B U) (j - 1) (by omega) * gsSqQ (rowTr B U) j hjk =
      gsSqQ B0 (j - 1) (by omega) * gsSqQ B j hjk := by
    simpa only [hsub, hBj1] using hmul
  nlinarith

end PrimalBounds

section DualBounds

variable {k : ℕ}

/-- Dual Cauchy–Schwarz lower bound at any index `q ∈ [a, c)`:
if `B' = rowTr B0 U` (`det B0 ≠ 0`, `det B' ≠ 0`) pairs with `dualVec B0 a c y` as `0`
on rows `< q` and `g ≠ 0` on row `q`, then `1 ≤ (dualSqNormQ B0 a c y / g^2) * gsSqQ B' q`. -/
theorem gsSqQ_dual_lower_of_pairing (B0 B' : Fin k → Fin k → ℤ)
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    {a c q : ℕ} (haq : a ≤ q) (hqc : q < c) (hc : c ≤ k)
    (y : ℕ → ℤ) {g : ℤ} (hg : g ≠ 0)
    (hpair : ∀ i : Fin k, i.val ≤ q →
      ∑ r : Fin k, dualVec B0 a c y r * (B' i r : ℚ) =
        if i.val = q then (g : ℚ) else 0) :
    1 ≤ (dualSqNormQ B0 a c y / (g : ℚ) ^ 2) * gsSqQ B' q (by omega) := by
  have hqk : q < k := by omega
  have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg
  obtain ⟨cc, hcc1, hcc0, hcc⟩ := (bStar_props B' hdet' q hqk).2.2
  have hdot1 : ∑ r : Fin k, (dualVec B0 a c y r / g) * bStar B' q hqk r = 1 := by
    have e1 : ∀ r : Fin k, (dualVec B0 a c y r / g) * bStar B' q hqk r =
        ∑ i : Fin k, cc i * ((dualVec B0 a c y r / g) * (B' i r : ℚ)) := by
      intro r
      rw [hcc r, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∀ i : Fin k, ∑ r : Fin k,
        cc i * ((dualVec B0 a c y r / g) * (B' i r : ℚ)) =
          cc i * (if i.val = q then 1 else 0) := by
      intro i
      by_cases hiq : i.val ≤ q
      · rw [← Finset.mul_sum]
        congr 1
        have hdiv : ∑ r : Fin k, (dualVec B0 a c y r / g) * (B' i r : ℚ) =
            (∑ r : Fin k, dualVec B0 a c y r * (B' i r : ℚ)) / g := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun r _ => by ring
        rw [hdiv, hpair i hiq]
        split_ifs
        · exact div_self hg'
        · exact zero_div _
      · have h0 := hcc0 i (by omega)
        simp [h0]
    rw [Finset.sum_congr rfl fun r _ => e1 r, Finset.sum_comm,
        Finset.sum_congr rfl fun i _ => e2 i]
    rw [Finset.sum_eq_single (⟨q, hqk⟩ : Fin k)]
    · simp [hcc1]
    · intro i _ hi
      have hne : i.val ≠ q := fun h => hi (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hCS : (∑ r : Fin k, (dualVec B0 a c y r / g) * bStar B' q hqk r) ^ 2 ≤
      (∑ r : Fin k, (dualVec B0 a c y r / g) ^ 2) *
        (∑ r : Fin k, (bStar B' q hqk r) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [hdot1] at hCS
  have hN : ∑ r : Fin k, (dualVec B0 a c y r / g) ^ 2 = dualSqNormQ B0 a c y / (g : ℚ) ^ 2 := by
    rw [dualSqNormQ_eq_norm B0 hdet0 hc y, Finset.sum_div]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hG : ∑ r : Fin k, (bStar B' q hqk r) ^ 2 = gsSqQ B' q hqk := by
    unfold gsSqQ gsDot
    exact Finset.sum_congr rfl fun r _ => sq _
  rw [hN, hG] at hCS
  simpa using hCS

/-- Lower bound on `dualSqNormQ B0 a q1 y`: if `y` is nonzero on `[a, q1)` and every
`gsSqQ B0 t ≤ M_gs` on `[a, q1)`, then `1 ≤ M_gs * dualSqNormQ B0 a q1 y`. -/
theorem dualSqNormQ_ge_inv_M_gs (B0 : Fin k → Fin k → ℤ) (hdet0 : (Matrix.of B0).det ≠ 0)
    {a q1 : ℕ} (hq1 : q1 ≤ k) (y : ℕ → ℤ) (hnz : ∃ t ∈ Finset.Ico a q1, y t ≠ 0)
    {M_gs : ℚ} (hM_pos : 0 < M_gs)
    (hgs : ∀ t ∈ Finset.Ico a q1, ∀ ht : t < k, gsSqQ B0 t ht ≤ M_gs) :
    1 ≤ M_gs * dualSqNormQ B0 a q1 y := by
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
  have hgs_m_le : gsSqQ B0 m hm_lt ≤ M_gs := hgs m hm_ico hm_lt
  have hym2 : (1 : ℚ) ≤ (y m : ℚ) ^ 2 := by
    have h1 : (1 : ℤ) ≤ |y m| := Int.one_le_abs hm_nz
    have h2 : (1 : ℤ) ≤ y m ^ 2 := by nlinarith [sq_abs (y m)]
    exact_mod_cast h2
  have hdiv : 1 / M_gs ≤ (y m : ℚ) ^ 2 / gsSqQ B0 m hm_lt := by
    rw [div_le_div_iff₀ hM_pos hgs_m_pos]
    nlinarith
  have hle : 1 / M_gs ≤ dualSqNormQ B0 a q1 y := le_trans hdiv hterm
  have hmul := mul_le_mul_of_nonneg_left hle hM_pos.le
  rwa [mul_one_div_cancel hM_pos.ne'] at hmul

/-- Dual upper bound on the carried row `q`: if `B' = rowTr B0 U` with
`IsWindowUnimodular k a (q + 1) U`, and `dualVec B0 a (q + 1) y` pairs with `B' i` (`i ≤ q`)
as `0` for `i < q` and `g ≠ 0` for `i = q`, then `dualSqNormQ B0 a (q + 1) y * gsSqQ B' q = g^2`. -/
theorem gsSqQ_dual_prefix_exact (B0 : Fin k → Fin k → ℤ) (hdet0 : (Matrix.of B0).det ≠ 0)
    {a q : ℕ} (haq : a ≤ q) (hqk : q < k)
    {U : Matrix (Fin k) (Fin k) ℤ} (hU : IsWindowUnimodular k a (q + 1) U)
    (y : ℕ → ℤ) {g : ℤ} (hg : g ≠ 0)
    (hpair : ∀ i : Fin k, i.val ≤ q →
      ∑ r : Fin k, dualVec B0 a (q + 1) y r * (rowTr B0 U i r : ℚ) =
        if i.val = q then (g : ℚ) else 0) :
    dualSqNormQ B0 a (q + 1) y * gsSqQ (rowTr B0 U) q hqk = (g : ℚ) ^ 2 := by
  let B' := rowTr B0 U
  have hdet' : (Matrix.of B').det ≠ 0 := det_rowTr_ne B0 hU hdet0
  have hgs_pos : 0 < gsSqQ B' q hqk := (bStar_props B' hdet' q hqk).2.1
  let v := dualVec B0 a (q + 1) y
  let w : Fin k → ℚ := fun r => v r - ((g : ℚ) / gsSqQ B' q hqk) * bStar B' q hqk r
  -- `w` is orthogonal to `B' i` for all `i ≤ q`.
  have hw_B' : ∀ i : Fin k, i.val ≤ q → ∑ r : Fin k, w r * (B' i r : ℚ) = 0 := by
    intro i hiq
    have hsplit : ∑ r : Fin k, w r * (B' i r : ℚ) =
        (∑ r : Fin k, v r * (B' i r : ℚ)) -
          ((g : ℚ) / gsSqQ B' q hqk) * (∑ r : Fin k, bStar B' q hqk r * (B' i r : ℚ)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by simp only [w]; ring
    rw [hsplit, hpair i hiq]
    have hbi : ∑ r : Fin k, bStar B' q hqk r * (B' i r : ℚ) =
        if i.val = q then gsSqQ B' q hqk else 0 := by
      have hexp := fun r => row_expand B' i.isLt r
      have hlin := lin_dot B' hdet' {q} (Finset.range (i.val + 1))
        (fun l hl => by simp at hl; subst hl; exact hqk)
        (fun l hl => by have := Finset.mem_range.mp hl; omega)
        (fun _ => 1) (fun l => uN B' l i.val)
      have he1 : ∑ r : Fin k, bStar B' q hqk r * (B' i r : ℚ) =
          ∑ r : Fin k, (∑ l ∈ ({q} : Finset ℕ), (1 : ℚ) * bsN B' l r) *
            (∑ l ∈ Finset.range (i.val + 1), uN B' l i.val * bsN B' l r) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hexp r, Finset.sum_singleton, one_mul, bsN_eq B' hqk r]
      rw [he1, hlin, eval_diag]
      by_cases heq : i.val = q
      · rw [if_pos heq]
        have hinter : ({q} : Finset ℕ) ∩ Finset.range (i.val + 1) = {q} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_range]
          constructor
          · exact fun h => h.1
          · intro h; subst h; exact ⟨rfl, by omega⟩
        rw [hinter, Finset.sum_singleton]
        simp [uN, heq, gsSqQ_eq_gsSqN B' hqk]
      · rw [if_neg heq]
        have hinter : ({q} : Finset ℕ) ∩ Finset.range (i.val + 1) = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.mem_range,
            Finset.notMem_empty, iff_false]
          rintro ⟨rfl, h2⟩; omega
        rw [hinter, Finset.sum_empty]
    rw [hbi]
    split_ifs
    · rw [div_mul_cancel₀ _ hgs_pos.ne', sub_self]
    · simp
  -- Hence `w` is orthogonal to `B0 t` for all `t ≤ q` (via `Uᵀ *ᵥ c' = 0` with `det U ≠ 0`).
  have hw_B0 : ∀ t : Fin k, t.val ≤ q → ∑ r : Fin k, w r * (B0 t r : ℚ) = 0 := by
    let c' : Fin k → ℚ := fun t => if t.val ≤ q then ∑ r : Fin k, w r * (B0 t r : ℚ) else 0
    let UQ : Matrix (Fin k) (Fin k) ℚ := U.map (Int.cast : ℤ → ℚ)
    have hmul0 : UQᵀ *ᵥ c' = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, UQ, Matrix.map_apply, Pi.zero_apply]
      by_cases hiq : i.val ≤ q
      · have hzero : ∀ t : Fin k, ¬t.val ≤ q → (U t i : ℚ) = 0 := by
          intro t ht
          by_cases hia : a ≤ i.val
          · exact_mod_cast hU.zero_below i hia (by omega) t (by omega)
          · have hout : ¬(a ≤ i.val ∧ i.val < q + 1) := fun h => hia h.1
            have h1 := hU.id_outside i hout t
            rw [if_neg (fun heq => by subst heq; omega)] at h1
            exact_mod_cast h1
        have hsum : ∑ t : Fin k, (U t i : ℚ) * c' t =
            ∑ t : Fin k, (U t i : ℚ) * (∑ r : Fin k, w r * (B0 t r : ℚ)) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : t.val ≤ q
          · simp [c', ht]
          · rw [hzero t ht, zero_mul, zero_mul]
        rw [hsum]
        calc ∑ t : Fin k, (U t i : ℚ) * (∑ r : Fin k, w r * (B0 t r : ℚ))
            = ∑ t : Fin k, ∑ r : Fin k, w r * ((U t i : ℚ) * (B0 t r : ℚ)) :=
              Finset.sum_congr rfl fun t _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
          _ = ∑ r : Fin k, w r * (∑ t : Fin k, (U t i : ℚ) * (B0 t r : ℚ)) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ r : Fin k, w r * (B' i r : ℚ) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              simp only [B', rowTr, Int.cast_sum, Int.cast_mul]
          _ = 0 := hw_B' i hiq
      · have hout : ¬(a ≤ i.val ∧ i.val < q + 1) := fun h => hiq (by omega)
        rw [Finset.sum_eq_single i]
        · simp [c', hiq]
        · intro t _ hti
          have h1 := hU.id_outside i hout t
          rw [if_neg hti] at h1
          simp [h1]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hdetQ : UQᵀ.det ≠ 0 := by
      rw [Matrix.det_transpose]
      have hmap : UQ.det = (U.det : ℚ) := by
        simpa [UQ] using (RingHom.map_det (Int.castRingHom ℚ) U).symm
      rw [hmap]
      exact_mod_cast hU.det_ne_zero
    have hc0 : c' = 0 := by
      have hinv := congrArg (UQᵀ⁻¹ *ᵥ ·) hmul0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetQ),
          Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact hinv
    intro t ht
    have h1 := congrFun hc0 t
    simpa [c', ht] using h1
  -- Since `w ∈ span(B0[0..q])` (via `v` and `bStar B' q`), `∑ r, w r ^ 2 = 0`.
  have hw_sq0 : ∑ r : Fin k, w r ^ 2 = 0 := by
    have hv_orth : ∑ r : Fin k, w r * v r = 0 := by
      calc ∑ r : Fin k, w r * v r
          = ∑ j ∈ Finset.Ico a (q + 1), (dualW B0 a y j / gsSqN B0 j) *
              (∑ r : Fin k, w r * bsN B0 j r) := by
            simp only [v, dualVec]
            calc ∑ r : Fin k, w r * ∑ j ∈ Finset.Ico a (q + 1), (dualW B0 a y j / gsSqN B0 j) * bsN B0 j r
                = ∑ r : Fin k, ∑ j ∈ Finset.Ico a (q + 1),
                    (dualW B0 a y j / gsSqN B0 j) * (w r * bsN B0 j r) :=
                  Finset.sum_congr rfl fun r _ => by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
              _ = ∑ j ∈ Finset.Ico a (q + 1), (dualW B0 a y j / gsSqN B0 j) *
                    (∑ r : Fin k, w r * bsN B0 j r) := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjq : j ≤ q := by have := (Finset.mem_Ico.mp hj).2; omega
            have hjk : j < k := by omega
            obtain ⟨cc, _, hcc0, hcc⟩ := (bStar_props B0 hdet0 j hjk).2.2
            have h0 : ∑ r : Fin k, w r * bsN B0 j r = 0 := by
              calc ∑ r : Fin k, w r * bsN B0 j r
                  = ∑ r : Fin k, w r * ∑ i : Fin k, cc i * (B0 i r : ℚ) :=
                    Finset.sum_congr rfl fun r _ => by rw [bsN_eq B0 hjk r, hcc r]
                _ = ∑ i : Fin k, cc i * (∑ r : Fin k, w r * (B0 i r : ℚ)) := by
                    calc ∑ r : Fin k, w r * ∑ i : Fin k, cc i * (B0 i r : ℚ)
                        = ∑ r : Fin k, ∑ i : Fin k, cc i * (w r * (B0 i r : ℚ)) :=
                          Finset.sum_congr rfl fun r _ => by
                            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
                      _ = ∑ i : Fin k, cc i * (∑ r : Fin k, w r * (B0 i r : ℚ)) := by
                          rw [Finset.sum_comm]
                          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
                _ = 0 := Finset.sum_eq_zero fun i _ => by
                    by_cases hi : i.val ≤ q
                    · rw [hw_B0 i hi, mul_zero]
                    · rw [hcc0 i (by omega), zero_mul]
            rw [h0, mul_zero]
    have hb_orth : ∑ r : Fin k, w r * bStar B' q hqk r = 0 := by
      obtain ⟨cc, _, hcc0, hcc⟩ := (bStar_props B' hdet' q hqk).2.2
      calc ∑ r : Fin k, w r * bStar B' q hqk r
          = ∑ r : Fin k, w r * ∑ i : Fin k, cc i * (B' i r : ℚ) :=
            Finset.sum_congr rfl fun r _ => by rw [hcc r]
        _ = ∑ i : Fin k, cc i * (∑ r : Fin k, w r * (B' i r : ℚ)) := by
            calc ∑ r : Fin k, w r * ∑ i : Fin k, cc i * (B' i r : ℚ)
                = ∑ r : Fin k, ∑ i : Fin k, cc i * (w r * (B' i r : ℚ)) :=
                  Finset.sum_congr rfl fun r _ => by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
              _ = ∑ i : Fin k, cc i * (∑ r : Fin k, w r * (B' i r : ℚ)) := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = 0 := Finset.sum_eq_zero fun i _ => by
            by_cases hi : i.val ≤ q
            · rw [hw_B' i hi, mul_zero]
            · rw [hcc0 i (by omega), zero_mul]
    calc ∑ r : Fin k, w r ^ 2 = ∑ r : Fin k, w r * w r := Finset.sum_congr rfl fun r _ => sq _
      _ = (∑ r : Fin k, w r * v r) -
            ((g : ℚ) / gsSqQ B' q hqk) * (∑ r : Fin k, w r * bStar B' q hqk r) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => by simp only [w]; ring
      _ = 0 := by rw [hv_orth, hb_orth, mul_zero, sub_zero]
  -- Hence `w r = 0` for all `r`, so `v = (g / gsSqQ B' q) • bStar B' q`.
  have hw0 : ∀ r : Fin k, v r = ((g : ℚ) / gsSqQ B' q hqk) * bStar B' q hqk r := by
    intro r
    have hle : w r ^ 2 ≤ ∑ r' : Fin k, w r' ^ 2 :=
      Finset.single_le_sum (fun r' _ => sq_nonneg (w r')) (Finset.mem_univ r)
    rw [hw_sq0] at hle
    have hwr : w r = 0 := sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
    simp only [w] at hwr
    linarith
  have hv_sq : ∑ r : Fin k, v r ^ 2 = ((g : ℚ) / gsSqQ B' q hqk) ^ 2 * gsSqQ B' q hqk := by
    calc ∑ r : Fin k, v r ^ 2
        = ∑ r : Fin k, ((g : ℚ) / gsSqQ B' q hqk) ^ 2 * (bStar B' q hqk r) ^ 2 :=
          Finset.sum_congr rfl fun r _ => by rw [hw0 r, mul_pow]
      _ = ((g : ℚ) / gsSqQ B' q hqk) ^ 2 * (∑ r : Fin k, (bStar B' q hqk r) ^ 2) :=
          (Finset.mul_sum _ _ _).symm
      _ = ((g : ℚ) / gsSqQ B' q hqk) ^ 2 * gsSqQ B' q hqk := by
          congr 1; unfold gsSqQ gsDot; exact Finset.sum_congr rfl fun r _ => sq _
  have hdsn : dualSqNormQ B0 a (q + 1) y = ∑ r : Fin k, v r ^ 2 := by
    rw [dualSqNormQ_eq_norm B0 hdet0 (a := a) (c := q + 1) (by omega) y]
    exact Finset.sum_congr rfl fun r _ => (sq _).symm
  rw [hdsn, hv_sq]
  change ((g : ℚ) / gsSqQ B' q hqk) ^ 2 * gsSqQ B' q hqk * gsSqQ B' q hqk = (g : ℚ) ^ 2
  field_simp [hgs_pos.ne']

/-- Dual 2×2 adjacent unimodular step bound: given `1 ≤ D_y * gsSqQ B' (j + 1)`,
the finalized row `j` satisfies `gsSqQ B' j ≤ (gsSqQ B0 (j + 1) * D_y) * gsSqQ B j`. -/
theorem gsSqQ_dual_adj2_step (B0 B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0)
    {j : ℕ} (hj1 : j + 1 < k)
    {U : Matrix (Fin k) (Fin k) ℤ} (hU : IsWindowUnimodular k j (j + 2) U)
    (hBj1 : gsSqQ B (j + 1) hj1 = gsSqQ B0 (j + 1) hj1)
    {D_y : ℚ}
    (hlow : 1 ≤ D_y * gsSqQ (rowTr B U) (j + 1) hj1) :
    gsSqQ (rowTr B U) j (by omega) ≤ (gsSqQ B0 (j + 1) hj1 * D_y) * gsSqQ B j (by omega) := by
  have hmul := gsSqQ_rowTr_adj2_mul B hdet hj1 hU
  have hpos_j1 : 0 < gsSqQ (rowTr B U) (j + 1) hj1 :=
    (bStar_props (rowTr B U) (det_rowTr_ne B hU hdet) (j + 1) hj1).2.1
  have hpos_j : 0 < gsSqQ (rowTr B U) j (by omega) :=
    (bStar_props (rowTr B U) (det_rowTr_ne B hU hdet) j (by omega)).2.1
  have hmul' : gsSqQ (rowTr B U) j (by omega) * gsSqQ (rowTr B U) (j + 1) hj1 =
      gsSqQ B j (by omega) * gsSqQ B0 (j + 1) hj1 := by
    rwa [hBj1] at hmul
  have h1 : gsSqQ (rowTr B U) j (by omega) ≤
      gsSqQ (rowTr B U) j (by omega) * (D_y * gsSqQ (rowTr B U) (j + 1) hj1) := by
    nlinarith
  calc gsSqQ (rowTr B U) j (by omega)
      ≤ gsSqQ (rowTr B U) j (by omega) * (D_y * gsSqQ (rowTr B U) (j + 1) hj1) := h1
    _ = D_y * (gsSqQ (rowTr B U) j (by omega) * gsSqQ (rowTr B U) (j + 1) hj1) := by ring
    _ = D_y * (gsSqQ B j (by omega) * gsSqQ B0 (j + 1) hj1) := by rw [hmul']
    _ = (gsSqQ B0 (j + 1) hj1 * D_y) * gsSqQ B j (by omega) := by ring

end DualBounds

section Chains

variable {k : ℕ}

/-- Witness that `B'` is obtained from `B` by a right-to-left sequence of adjacent 2×2
primal Euclid steps (`j` down to `a`) reducing `x[a..j]`. -/
inductive IsPrimalEuclidChain (k a : ℕ) :
    ℕ → (Fin k → Fin k → ℤ) → (Fin k → Fin k → ℤ) → (ℕ → ℤ) → Prop
  | base (B : Fin k → Fin k → ℤ) (x : ℕ → ℤ) :
      IsPrimalEuclidChain k a a B B x
  | step {j : ℕ} (haj : a < j) (hjk : j < k)
      {B B' : Fin k → Fin k → ℤ} {x x' : ℕ → ℤ}
      (U1 : Matrix (Fin k) (Fin k) ℤ)
      (hU1 : IsWindowUnimodular k (j - 1) (j + 1) U1)
      (g1 : ℤ)
      (hinv : ∀ col : Fin k,
        g1 * rowTr B U1 ⟨j - 1, by omega⟩ col =
          x (j - 1) * B ⟨j - 1, by omega⟩ col + x j * B ⟨j, hjk⟩ col)
      (hgcd : g1.natAbs = Nat.gcd (x (j - 1)).natAbs (x j).natAbs)
      (hg0 : g1 = 0 → U1 = 1)
      (hx'_eq : x' (j - 1) = g1)
      (hx'_oth : ∀ t, a ≤ t → t < j - 1 → x' t = x t)
      (hrest : IsPrimalEuclidChain k a (j - 1) (rowTr B U1) B' x') :
      IsPrimalEuclidChain k a j B B' x

/-- Witness that `B'` is obtained from `B` by a left-to-right sequence of adjacent 2×2
dual Euclid steps (`j` up to `c - 1`) reducing `y[j..c-1]`. -/
inductive IsDualEuclidChain (k a c : ℕ) :
    ℕ → (Fin k → Fin k → ℤ) → (Fin k → Fin k → ℤ) → (ℕ → ℤ) → Prop
  | base (B : Fin k → Fin k → ℤ) (y : ℕ → ℤ) :
      IsDualEuclidChain k a c (c - 1) B B y
  | step {j : ℕ} (haj : a ≤ j) (hj1c : j + 1 < c) (hck : c ≤ k)
      {B B' : Fin k → Fin k → ℤ} {y y' : ℕ → ℤ}
      (U1 : Matrix (Fin k) (Fin k) ℤ)
      (hU1 : IsWindowUnimodular k j (j + 2) U1)
      (g1 : ℤ)
      (hinv : ∀ v : Fin k → ℤ,
        v ⟨j, by omega⟩ = y j → v ⟨j + 1, by omega⟩ = y (j + 1) →
        (U1ᵀ *ᵥ v) ⟨j, by omega⟩ = 0 ∧
        (U1ᵀ *ᵥ v) ⟨j + 1, by omega⟩ = g1 ∧
        ∀ i : Fin k, i ≠ ⟨j, by omega⟩ → i ≠ ⟨j + 1, by omega⟩ → (U1ᵀ *ᵥ v) i = v i)
      (hgcd : g1.natAbs = Nat.gcd (y j).natAbs (y (j + 1)).natAbs)
      (hg0 : g1 = 0 → U1 = 1)
      (hy'_eq : y' (j + 1) = g1)
      (hy'_oth : ∀ t, j + 1 < t → t < c → y' t = y t)
      (hrest : IsDualEuclidChain k a c (j + 1) (rowTr B U1) B' y') :
      IsDualEuclidChain k a c j B B' y

/-- Outside `[a, j + 1)`, `IsPrimalEuclidChain` preserves `gsSqQ` identically. -/
theorem IsPrimalEuclidChain.gsSqQ_outside {a j : ℕ} {B B' : Fin k → Fin k → ℤ} {x : ℕ → ℤ}
    (hc : IsPrimalEuclidChain k a j B B' x) (hdet : (Matrix.of B).det ≠ 0)
    {t : ℕ} (ht : t < k) (hout : t < a ∨ j < t) :
    gsSqQ B' t ht = gsSqQ B t ht := by
  induction hc with
  | base _ _ => rfl
  | @step j' haj hjk B0 Bf x0 x1 U1 hU1 g1 _ _ _ _ _ hrest ih =>
    have hdet1 : (Matrix.of (rowTr B0 U1)).det ≠ 0 := det_rowTr_ne B0 hU1 hdet
    rw [ih hdet1 (by omega)]
    rcases hout with hlt | hgt
    · exact gsSqQ_rowTr_outside_lt B0 hU1 ht (by omega)
    · exact gsSqQ_rowTr_outside_ge B0 hdet hU1 ht (by omega)

/-- Outside `[j, c)`, `IsDualEuclidChain` preserves `gsSqQ` identically. -/
theorem IsDualEuclidChain.gsSqQ_outside {a c j : ℕ} {B B' : Fin k → Fin k → ℤ} {y : ℕ → ℤ}
    (hc : IsDualEuclidChain k a c j B B' y) (hdet : (Matrix.of B).det ≠ 0)
    {t : ℕ} (ht : t < k) (hout : t < j ∨ c ≤ t) :
    gsSqQ B' t ht = gsSqQ B t ht := by
  induction hc with
  | base _ _ => rfl
  | @step j' haj hj1c hck B0 Bf y0 y1 U1 hU1 g1 _ _ _ _ _ hrest ih =>
    have hdet1 : (Matrix.of (rowTr B0 U1)).det ≠ 0 := det_rowTr_ne B0 hU1 hdet
    rw [ih hdet1 (by omega)]
    rcases hout with hlt | hgt
    · exact gsSqQ_rowTr_outside_lt B0 hU1 ht (by omega)
    · exact gsSqQ_rowTr_outside_ge B0 hdet hU1 ht (by omega)

theorem IsPrimalEuclidChain.congr_x {a j : ℕ} {B B' : Fin k → Fin k → ℤ} {x1 x2 : ℕ → ℤ}
    (hc : IsPrimalEuclidChain k a j B B' x1)
    (heq : ∀ t, a ≤ t → t ≤ j → x1 t = x2 t) :
    IsPrimalEuclidChain k a j B B' x2 := by
  cases hc with
  | base _ _ => exact IsPrimalEuclidChain.base _ _
  | step haj hjk U1 hU1 g1 hinv hgcd hg0 hx'_eq hx'_oth hrest =>
    exact IsPrimalEuclidChain.step haj hjk U1 hU1 g1
      (fun col => by rw [← heq (j - 1) (by omega) (by omega), ← heq j (by omega) (le_refl _)]; exact hinv col)
      (by rw [← heq (j - 1) (by omega) (by omega), ← heq j (by omega) (le_refl _)]; exact hgcd)
      hg0
      hx'_eq
      (fun t ht1 ht2 => (hx'_oth t ht1 ht2).trans (heq t ht1 (by omega)))
      hrest

theorem IsDualEuclidChain.congr_y {a c j : ℕ} {B B' : Fin k → Fin k → ℤ} {y1 y2 : ℕ → ℤ}
    (hc : IsDualEuclidChain k a c j B B' y1)
    (heq : ∀ t, j ≤ t → t < c → y1 t = y2 t) :
    IsDualEuclidChain k a c j B B' y2 := by
  cases hc with
  | base _ _ => exact IsDualEuclidChain.base _ _
  | step haj hj1c hck U1 hU1 g1 hinv hgcd hg0 hy'_eq hy'_oth hrest =>
    exact IsDualEuclidChain.step haj hj1c hck U1 hU1 g1
      (fun v hv1 hv2 => hinv v (hv1.trans (heq j (le_refl _) (by omega)).symm)
        (hv2.trans (heq (j + 1) (by omega) hj1c).symm))
      (by rw [← heq j (le_refl _) (by omega), ← heq (j + 1) (by omega) hj1c]; exact hgcd)
      hg0
      hy'_eq
      (fun t ht1 ht2 => (hy'_oth t ht1 ht2).trans (heq t (by omega) ht2))
      hrest

end Chains

end HermiteSVP.EuclidGS
