/-
Copyright (c) 2026 Anthropic, PBC. Adapted for `HermiteSVP` (`theorem/Challenge.lean`, Lean v4.36.0).
SPDX-License-Identifier: Apache-2.0

Fixed-point Cholesky / row-major basis bridge to `DualBKZ`:
connects row-vector bases `R : Fin n → Fin n → ℤ`, local block-unimodular row updates
`SameRowBlock a k R R'`, multiplicative `gsSq` block-product inequalities, and fixed-point
Cholesky `(1 ± η)` relative-error slack absorbers directly to `DualBKZ.BlockStep`,
`DualBKZ.ForwardSweep`, `DualBKZ.BackwardSweep`, `DualBKZ.DBKZRun`, and
`DualBKZ.hermiteShortVector_of_dbkz_input` (with `Real.logb`-free `Nat`/`ℝ` tour-count
discharge helpers for `dim-64` through `dim-1024`).
-/
import Submission.AnthropicLattice.FPSlideBridge

namespace HermiteSVP.AnthropicLattice.FPDBKZ

open Matrix Finset Real HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.FPBridge

/-! ## Row-Major Local Block Updates (`SameRowBlock`) → `IsBlockUnimodular` -/

/-- A row-major basis update `R ↦ R'` acting only on rows `[a, a + k)`:
rows outside `[a, a + k)` are unchanged, every updated row in `[a, a + k)` lies in the integer
span of rows `< a + k` of `R` (allowing arbitrary `GL_k(ℤ)` block updates plus size reduction
against rows `< a`), and the full row lattice is preserved (`SameRowLat R R'`). -/
structure SameRowBlock {n : ℕ} (a k : ℕ) (R R' : Fin n → Fin n → ℤ) : Prop where
  sameLat : SameRowLat R R'
  fixLeft : ∀ i : Fin n, i.val < a → R' i = R i
  fixRight : ∀ i : Fin n, a + k ≤ i.val → R' i = R i
  spanBlock : ∀ i : Fin n, a ≤ i.val → i.val < a + k →
    ∃ c : Fin n → ℤ, (∀ j : Fin n, a + k ≤ j.val → c j = 0) ∧
      ∀ r : Fin n, R' i r = ∑ j : Fin n, c j * R j r

/-- Any `SameRowBlock a k R R'` on a nonsingular basis `R` is realized by right-multiplication
`rowToCol R' = rowToCol R * U` with `IsBlockUnimodular a k U`. -/
theorem SameRowBlock.exists_blockUnimodular {n a k : ℕ} {R R' : Fin n → Fin n → ℤ}
    (hR : (rowToCol R).det ≠ 0) (hblk : SameRowBlock a k R R') :
    ∃ U : Matrix (Fin n) (Fin n) ℤ,
      IsBlockUnimodular a k U ∧ rowToCol R' = rowToCol R * U := by
  classical
  have hrow : ∀ i : Fin n, ∃ c : Fin n → ℤ,
      (i.val < a → ∀ j : Fin n, c j = if i = j then 1 else 0) ∧
      (a + k ≤ i.val → ∀ j : Fin n, c j = if i = j then 1 else 0) ∧
      (i.val < a + k → ∀ j : Fin n, a + k ≤ j.val → c j = 0) ∧
      (∀ r : Fin n, R' i r = ∑ j : Fin n, c j * R j r) := by
    intro i
    by_cases hlt : i.val < a
    · refine ⟨fun j => if i = j then 1 else 0, fun _ _ => rfl, fun h => by omega, ?_, ?_⟩
      · intro _ j hj
        have hne : i ≠ j := fun h => by subst h; omega
        simp [hne]
      · intro r
        rw [hblk.fixLeft i hlt]
        simp
    · by_cases hge : a + k ≤ i.val
      · refine ⟨fun j => if i = j then 1 else 0, fun h => by omega, fun _ _ => rfl,
          fun h => by omega, ?_⟩
        intro r
        rw [hblk.fixRight i hge]
        simp
      · obtain ⟨c, hc0, hc_eq⟩ := hblk.spanBlock i (by omega) (by omega)
        exact ⟨c, fun h => by omega, fun h => by omega, fun _ => hc0, hc_eq⟩
  choose Urow hU_left hU_right hU_upper hU_eq using hrow
  choose Vrow hV_eq using hblk.sameLat.2
  let MU : Matrix (Fin n) (Fin n) ℤ := Matrix.of Urow
  let MV : Matrix (Fin n) (Fin n) ℤ := Matrix.of Vrow
  have hR'_mat : Matrix.of R' = MU * Matrix.of R := by
    ext i r
    simpa [MU, Matrix.mul_apply] using hU_eq i r
  have hR_mat : Matrix.of R = MV * Matrix.of R' := by
    ext i r
    simpa [MV, Matrix.mul_apply] using hV_eq i r
  have hdet_R : (Matrix.of R).det ≠ 0 := by
    rw [← Matrix.det_transpose]
    exact hR
  have hdet_eq : (Matrix.of R).det = MV.det * MU.det * (Matrix.of R).det := by
    conv_lhs => rw [hR_mat, hR'_mat]
    rw [Matrix.det_mul, Matrix.det_mul, mul_assoc]
  have hVU_det : MV.det * MU.det = 1 := by
    have : (MV.det * MU.det) * (Matrix.of R).det = 1 * (Matrix.of R).det := by linarith
    exact mul_right_cancel₀ hdet_R this
  refine ⟨MUᵀ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [Matrix.det_transpose]
    exact isUnit_iff_exists_inv.mpr ⟨MV.det, by rw [mul_comm]; exact hVU_det⟩
  · intro r c hc
    change Urow c r = if r = c then 1 else 0
    rw [hU_left c hc r]
    by_cases hrc : r = c <;> simp [hrc, eq_comm]
  · intro r c hc hr
    change Urow c r = 0
    exact hU_upper c hc r hr
  · intro r c hc
    change Urow c r = if r = c then 1 else 0
    rw [hU_right c hc r]
    by_cases hrc : r = c <;> simp [hrc, eq_comm]
  · unfold rowToCol
    rw [hR'_mat, Matrix.transpose_mul]

/-! ## Multiplicative `gsSq` Block-Product Bridges to `DualBKZ.BlockStep` -/

/-- Primal `DualBKZ.BlockStep` on `[a, a + κ + 1)` from a block-unimodular transform `U`
and the multiplicative `gsSq`-product bound on the post-update basis `C * U`. -/
theorem primalBlockStep_of_gsSq_prod {n κ a : ℕ} {h : ℝ}
    {C : Basis n} {U : Matrix (Fin n) (Fin n) ℤ}
    (hC : C.det ≠ 0) (hh : 0 < h)
    (hU : IsBlockUnimodular a (κ + 1) U)
    (hprimal : gsSq (C * U) a ^ (κ + 1) ≤
      h ^ (2 * (κ + 1)) * ∏ j ∈ Finset.range (κ + 1), gsSq (C * U) (a + j)) :
    BlockStep h κ a (a + 1) a (a + (κ + 1)) C (C * U) := by
  have hCU : (C * U).det ≠ 0 := SameLattice.det_ne_zero ⟨U, hU.unimodular, rfl⟩ hC
  have hvol_a : vol (C * U) a = vol C a := hU.vol_eq_of_le C le_rfl
  have hvol_end : vol (C * U) (a + (κ + 1)) = vol C (a + (κ + 1)) := hU.vol_eq_of_ge C le_rfl
  refine hU.blockStep ?_
  have hk_pos : (0 : ℝ) < (κ : ℝ) + 1 := by positivity
  have hgs_pos : 0 < gsSq (C * U) a := gsSq_pos hCU a
  have hprod_eq : ∏ j ∈ Finset.range (κ + 1), gsSq (C * U) (a + j) =
      vol C (a + (κ + 1)) / vol C a := by
    rw [← vol_div_eq_prod_gsSq hCU a (κ + 1), hvol_end, hvol_a]
  rw [hprod_eq] at hprimal
  have hratio_pos : 0 < vol C (a + (κ + 1)) / vol C a :=
    div_pos (vol_pos hC _) (vol_pos hC _)
  have hlog := Real.log_le_log (pow_pos hgs_pos (κ + 1)) hprimal
  rw [Real.log_pow, Real.log_mul (pow_pos hh _).ne' hratio_pos.ne', Real.log_pow,
    Real.log_div (vol_pos hC _).ne' (vol_pos hC _).ne'] at hlog
  have hstep_a1 : logVol (C * U) (a + 1) = logVol C a + Real.log (gsSq (C * U) a) := by
    unfold logVol
    rw [vol_succ hCU a, hvol_a, Real.log_mul (vol_pos hC a).ne' hgs_pos.ne']
  rw [hstep_a1]
  have hmul : ((κ : ℝ) + 1) * Real.log (gsSq (C * U) a) ≤
      ((κ : ℝ) + 1) * (2 * Real.log h + (logVol C (a + (κ + 1)) - logVol C a) / ((κ : ℝ) + 1)) := by
    have hrhs : ((κ : ℝ) + 1) * (2 * Real.log h + (logVol C (a + (κ + 1)) - logVol C a) / ((κ : ℝ) + 1)) =
        ((2 * (κ + 1) : ℕ) : ℝ) * Real.log h + (Real.log (vol C (a + (κ + 1))) - Real.log (vol C a)) := by
      unfold logVol; push_cast; field_simp
    rw [hrhs]
    simpa [Nat.cast_add, Nat.cast_one] using hlog
  have hle : Real.log (gsSq (C * U) a) ≤
      2 * Real.log h + (logVol C (a + (κ + 1)) - logVol C a) / ((κ : ℝ) + 1) :=
    le_of_mul_le_mul_left hmul hk_pos
  linarith

/-- Dual `DualBKZ.BlockStep` on `[a, a + κ + 1)` from a block-unimodular transform `U`
and the multiplicative `gsSq`-product bound on the post-update basis `C * U`. -/
theorem dualBlockStep_of_gsSq_prod {n κ a : ℕ} {h : ℝ}
    {C : Basis n} {U : Matrix (Fin n) (Fin n) ℤ}
    (hC : C.det ≠ 0) (hh : 0 < h)
    (hU : IsBlockUnimodular a (κ + 1) U)
    (hdual : ∏ j ∈ Finset.range (κ + 1), gsSq (C * U) (a + j) ≤
      h ^ (2 * (κ + 1)) * gsSq (C * U) (a + κ) ^ (κ + 1)) :
    BlockStep h κ a (a + κ) (a + (κ + 1)) a C (C * U) := by
  have hCU : (C * U).det ≠ 0 := SameLattice.det_ne_zero ⟨U, hU.unimodular, rfl⟩ hC
  have hvol_a : vol (C * U) a = vol C a := hU.vol_eq_of_le C le_rfl
  have hvol_end : vol (C * U) (a + (κ + 1)) = vol C (a + (κ + 1)) := hU.vol_eq_of_ge C le_rfl
  refine hU.blockStep ?_
  have hk_pos : (0 : ℝ) < (κ : ℝ) + 1 := by positivity
  have hgs_pos : 0 < gsSq (C * U) (a + κ) := gsSq_pos hCU (a + κ)
  have hprod_eq : ∏ j ∈ Finset.range (κ + 1), gsSq (C * U) (a + j) =
      vol C (a + (κ + 1)) / vol C a := by
    rw [← vol_div_eq_prod_gsSq hCU a (κ + 1), hvol_end, hvol_a]
  rw [hprod_eq] at hdual
  have hratio_pos : 0 < vol C (a + (κ + 1)) / vol C a :=
    div_pos (vol_pos hC _) (vol_pos hC _)
  have hlog := Real.log_le_log hratio_pos hdual
  rw [Real.log_div (vol_pos hC _).ne' (vol_pos hC _).ne',
    Real.log_mul (pow_pos hh _).ne' (pow_pos hgs_pos _).ne',
    Real.log_pow, Real.log_pow] at hlog
  have hvol_step : logVol C (a + (κ + 1)) = logVol (C * U) (a + κ) + Real.log (gsSq (C * U) (a + κ)) := by
    unfold logVol
    rw [← hvol_end, ← Nat.add_assoc, vol_succ hCU (a + κ),
      Real.log_mul (vol_pos hCU (a + κ)).ne' hgs_pos.ne']
  have hmul : ((κ : ℝ) + 1) * (logVol (C * U) (a + κ) - logVol C (a + (κ + 1))) ≤
      ((κ : ℝ) + 1) * (2 * Real.log h + (logVol C a - logVol C (a + (κ + 1))) / ((κ : ℝ) + 1)) := by
    have hrhs : ((κ : ℝ) + 1) * (2 * Real.log h + (logVol C a - logVol C (a + (κ + 1))) / ((κ : ℝ) + 1)) =
        ((2 * (κ + 1) : ℕ) : ℝ) * Real.log h + (Real.log (vol C a) - Real.log (vol C (a + (κ + 1)))) := by
      unfold logVol; push_cast; field_simp
    rw [hrhs]
    have hlhs : ((κ : ℝ) + 1) * (logVol (C * U) (a + κ) - logVol C (a + (κ + 1))) =
        -(((κ + 1 : ℕ) : ℝ) * Real.log (gsSq (C * U) (a + κ))) := by
      rw [hvol_step]; push_cast; ring
    rw [hlhs]
    linarith
  have hle : logVol (C * U) (a + κ) - logVol C (a + (κ + 1)) ≤
      2 * Real.log h + (logVol C a - logVol C (a + (κ + 1))) / ((κ : ℝ) + 1) :=
    le_of_mul_le_mul_left hmul hk_pos
  linarith

/-! ## Fixed-Point Relative-Error Slack Absorbers (`(1 - η) * gsSq ≤ D ≤ (1 + η) * gsSq`) -/

/-- Absorb fixed-point Cholesky relative error `(1 - η) * gsSq ≤ D ≤ (1 + η) * gsSq` on the
post-update basis `C * U` directly into a primal `BlockStep` with factor
`h * Real.sqrt ((1 + η) / (1 - η))`. -/
theorem primalBlockStep_of_fp_approx {n κ a : ℕ} {h η : ℝ}
    {C : Basis n} {U : Matrix (Fin n) (Fin n) ℤ} {D : ℕ → ℝ}
    (hC : C.det ≠ 0) (hh : 0 < h) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hU : IsBlockUnimodular a (κ + 1) U)
    (hD_lo : ∀ j < κ + 1, (1 - η) * gsSq (C * U) (a + j) ≤ D (a + j))
    (hD_hi : ∀ j < κ + 1, D (a + j) ≤ (1 + η) * gsSq (C * U) (a + j))
    (hfp : D a ^ (κ + 1) ≤ h ^ (2 * (κ + 1)) * ∏ j ∈ Finset.range (κ + 1), D (a + j)) :
    BlockStep (h * Real.sqrt ((1 + η) / (1 - η))) κ a (a + 1) a (a + (κ + 1)) C (C * U) := by
  have hCU : (C * U).det ≠ 0 := SameLattice.det_ne_zero ⟨U, hU.unimodular, rfl⟩ hC
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  have h1p : 0 < 1 + η := by linarith
  have hrat_pos : 0 < (1 + η) / (1 - η) := div_pos h1p h1m
  refine primalBlockStep_of_gsSq_prod hC (mul_pos hh (Real.sqrt_pos.mpr hrat_pos)) hU ?_
  have hlhs : ((1 - η) * gsSq (C * U) a) ^ (κ + 1) ≤ D a ^ (κ + 1) := by
    have h0 := hD_lo 0 (Nat.zero_lt_succ κ)
    rw [Nat.add_zero] at h0
    exact pow_le_pow_left₀ (mul_nonneg h1m.le (gsSq_pos hCU a).le) h0 (κ + 1)
  have hprod_hi : ∀ m ≤ κ + 1, ∏ j ∈ Finset.range m, D (a + j) ≤
      ∏ j ∈ Finset.range m, ((1 + η) * gsSq (C * U) (a + j)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hr : r < κ + 1 := hm
      have hDr_nn : 0 ≤ D (a + r) :=
        (mul_nonneg h1m.le (gsSq_pos hCU _).le).trans (hD_lo r hr)
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.range r, ((1 + η) * gsSq (C * U) (a + j)) :=
        Finset.prod_nonneg fun _ _ => mul_nonneg h1p.le (gsSq_pos hCU _).le
      exact mul_le_mul (ih (Nat.le_of_lt hr)) (hD_hi r hr) hDr_nn hprod_nn
  have hrhs : ∏ j ∈ Finset.range (κ + 1), D (a + j) ≤
      (1 + η) ^ (κ + 1) * ∏ j ∈ Finset.range (κ + 1), gsSq (C * U) (a + j) := by
    calc ∏ j ∈ Finset.range (κ + 1), D (a + j)
        ≤ ∏ j ∈ Finset.range (κ + 1), ((1 + η) * gsSq (C * U) (a + j)) := hprod_hi (κ + 1) le_rfl
      _ = (∏ _j ∈ Finset.range (κ + 1), (1 + η)) *
            ∏ j ∈ Finset.range (κ + 1), gsSq (C * U) (a + j) := Finset.prod_mul_distrib
      _ = (1 + η) ^ (κ + 1) * ∏ j ∈ Finset.range (κ + 1), gsSq (C * U) (a + j) := by simp
  have hcomb : (1 - η) ^ (κ + 1) * gsSq (C * U) a ^ (κ + 1) ≤
      h ^ (2 * (κ + 1)) * ((1 + η) ^ (κ + 1) * ∏ j ∈ Finset.range (κ + 1), gsSq (C * U) (a + j)) := by
    rw [← mul_pow]
    exact hlhs.trans (hfp.trans (mul_le_mul_of_nonneg_left hrhs (pow_nonneg hh.le _)))
  have hsqrt_pow : (h * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * (κ + 1)) =
      h ^ (2 * (κ + 1)) * ((1 + η) / (1 - η)) ^ (κ + 1) := by
    rw [mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt hrat_pos.le]
  rw [hsqrt_pow, div_pow]
  have h1mk : 0 < (1 - η) ^ (κ + 1) := pow_pos h1m (κ + 1)
  refine le_of_mul_le_mul_left ?_ h1mk
  have halg : (1 - η) ^ (κ + 1) * (h ^ (2 * (κ + 1)) * ((1 + η) ^ (κ + 1) / (1 - η) ^ (κ + 1)) *
      ∏ j ∈ Finset.range (κ + 1), gsSq (C * U) (a + j)) =
      h ^ (2 * (κ + 1)) * ((1 + η) ^ (κ + 1) * ∏ j ∈ Finset.range (κ + 1), gsSq (C * U) (a + j)) := by
    field_simp
  linarith

/-- Absorb fixed-point Cholesky relative error `(1 - η) * gsSq ≤ D ≤ (1 + η) * gsSq` on the
post-update basis `C * U` directly into a dual `BlockStep` with factor
`h * Real.sqrt ((1 + η) / (1 - η))`. -/
theorem dualBlockStep_of_fp_approx {n κ a : ℕ} {h η : ℝ}
    {C : Basis n} {U : Matrix (Fin n) (Fin n) ℤ} {D : ℕ → ℝ}
    (hC : C.det ≠ 0) (hh : 0 < h) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hU : IsBlockUnimodular a (κ + 1) U)
    (hD_lo : ∀ j < κ + 1, (1 - η) * gsSq (C * U) (a + j) ≤ D (a + j))
    (hD_hi : ∀ j < κ + 1, D (a + j) ≤ (1 + η) * gsSq (C * U) (a + j))
    (hfp : ∏ j ∈ Finset.range (κ + 1), D (a + j) ≤ h ^ (2 * (κ + 1)) * D (a + κ) ^ (κ + 1)) :
    BlockStep (h * Real.sqrt ((1 + η) / (1 - η))) κ a (a + κ) (a + (κ + 1)) a C (C * U) := by
  have hCU : (C * U).det ≠ 0 := SameLattice.det_ne_zero ⟨U, hU.unimodular, rfl⟩ hC
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  have h1p : 0 < 1 + η := by linarith
  have hrat_pos : 0 < (1 + η) / (1 - η) := div_pos h1p h1m
  refine dualBlockStep_of_gsSq_prod hC (mul_pos hh (Real.sqrt_pos.mpr hrat_pos)) hU ?_
  have hprod_lo : ∀ m ≤ κ + 1, ∏ j ∈ Finset.range m, ((1 - η) * gsSq (C * U) (a + j)) ≤
      ∏ j ∈ Finset.range m, D (a + j) := by
    intro m hm
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hr : r < κ + 1 := hm
      have hprod_nn : 0 ≤ ∏ j ∈ Finset.range r, D (a + j) :=
        Finset.prod_nonneg fun j hj =>
          (mul_nonneg h1m.le (gsSq_pos hCU _).le).trans
            (hD_lo j ((Finset.mem_range.mp hj).trans hr))
      exact mul_le_mul (ih (Nat.le_of_lt hr)) (hD_lo r hr)
        (mul_nonneg h1m.le (gsSq_pos hCU _).le) hprod_nn
  have hlhs : (1 - η) ^ (κ + 1) * ∏ j ∈ Finset.range (κ + 1), gsSq (C * U) (a + j) ≤
      ∏ j ∈ Finset.range (κ + 1), D (a + j) := by
    calc (1 - η) ^ (κ + 1) * ∏ j ∈ Finset.range (κ + 1), gsSq (C * U) (a + j)
        = (∏ _j ∈ Finset.range (κ + 1), (1 - η)) *
            ∏ j ∈ Finset.range (κ + 1), gsSq (C * U) (a + j) := by simp
      _ = ∏ j ∈ Finset.range (κ + 1), ((1 - η) * gsSq (C * U) (a + j)) :=
            Finset.prod_mul_distrib.symm
      _ ≤ ∏ j ∈ Finset.range (κ + 1), D (a + j) := hprod_lo (κ + 1) le_rfl
  have hκ_lt : κ < κ + 1 := Nat.lt_succ_self κ
  have hrhs_D : D (a + κ) ^ (κ + 1) ≤ ((1 + η) * gsSq (C * U) (a + κ)) ^ (κ + 1) :=
    pow_le_pow_left₀
      ((mul_nonneg h1m.le (gsSq_pos hCU _).le).trans (hD_lo κ hκ_lt))
      (hD_hi κ hκ_lt) (κ + 1)
  have hcomb : (1 - η) ^ (κ + 1) * ∏ j ∈ Finset.range (κ + 1), gsSq (C * U) (a + j) ≤
      h ^ (2 * (κ + 1)) * ((1 + η) ^ (κ + 1) * gsSq (C * U) (a + κ) ^ (κ + 1)) := by
    rw [← mul_pow]
    exact hlhs.trans (hfp.trans (mul_le_mul_of_nonneg_left hrhs_D (pow_nonneg hh.le _)))
  have hsqrt_pow : (h * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * (κ + 1)) =
      h ^ (2 * (κ + 1)) * ((1 + η) / (1 - η)) ^ (κ + 1) := by
    rw [mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt hrat_pos.le]
  rw [hsqrt_pow, div_pow]
  have h1mk : 0 < (1 - η) ^ (κ + 1) := pow_pos h1m (κ + 1)
  refine le_of_mul_le_mul_left ?_ h1mk
  have halg : (1 - η) ^ (κ + 1) * (h ^ (2 * (κ + 1)) * ((1 + η) ^ (κ + 1) / (1 - η) ^ (κ + 1)) *
      gsSq (C * U) (a + κ) ^ (κ + 1)) =
      h ^ (2 * (κ + 1)) * ((1 + η) ^ (κ + 1) * gsSq (C * U) (a + κ) ^ (κ + 1)) := by
    field_simp
  linarith

/-! ## Row-Major Convenience Wrappers (`ForwardSweep` / `BackwardSweep` Exact Index Shapes) -/

/-- Row-major primal `BlockStep` matching `ForwardSweep.succ` directly. -/
theorem rowPrimalBlockStep_of_gsSq_prod {n κ a : ℕ} {h : ℝ} {R R' : Fin n → Fin n → ℤ}
    (hR : (rowToCol R).det ≠ 0) (hh : 0 < h)
    (hblk : SameRowBlock a (κ + 1) R R')
    (hprimal : gsSq (rowToCol R') a ^ (κ + 1) ≤
      h ^ (2 * (κ + 1)) * ∏ j ∈ Finset.range (κ + 1), gsSq (rowToCol R') (a + j)) :
    BlockStep h κ a (a + 1) a (a + (κ + 1)) (rowToCol R) (rowToCol R') := by
  obtain ⟨U, hU, hEq⟩ := hblk.exists_blockUnimodular hR
  rw [hEq] at hprimal ⊢
  exact primalBlockStep_of_gsSq_prod hR hh hU hprimal

/-- Row-major primal `BlockStep` with fixed-point Cholesky `(1 ± η)` slack absorber. -/
theorem rowPrimalBlockStep_of_fp_approx {n κ a : ℕ} {h η : ℝ}
    {R R' : Fin n → Fin n → ℤ} {D : ℕ → ℝ}
    (hR : (rowToCol R).det ≠ 0) (hh : 0 < h) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hblk : SameRowBlock a (κ + 1) R R')
    (hD_lo : ∀ j < κ + 1, (1 - η) * gsSq (rowToCol R') (a + j) ≤ D (a + j))
    (hD_hi : ∀ j < κ + 1, D (a + j) ≤ (1 + η) * gsSq (rowToCol R') (a + j))
    (hfp : D a ^ (κ + 1) ≤ h ^ (2 * (κ + 1)) * ∏ j ∈ Finset.range (κ + 1), D (a + j)) :
    BlockStep (h * Real.sqrt ((1 + η) / (1 - η))) κ a (a + 1) a (a + (κ + 1))
      (rowToCol R) (rowToCol R') := by
  obtain ⟨U, hU, hEq⟩ := hblk.exists_blockUnimodular hR
  rw [hEq] at hD_lo hD_hi ⊢
  exact primalBlockStep_of_fp_approx hR hh hη0 hη1 hU hD_lo hD_hi hfp

/-- Row-major dual `BlockStep` with exact `BackwardSweep.succ` indices
`(n - (κ + 1) - i, n - (i + 1), n - i, n - (i + (κ + 1)))`. -/
theorem rowDualBlockStep_backward_of_gsSq_prod {n κ i : ℕ} {h : ℝ} {R R' : Fin n → Fin n → ℤ}
    (hi : i + (κ + 1) ≤ n) (hR : (rowToCol R).det ≠ 0) (hh : 0 < h)
    (hblk : SameRowBlock (n - (κ + 1) - i) (κ + 1) R R')
    (hdual : ∏ j ∈ Finset.range (κ + 1), gsSq (rowToCol R') (n - (κ + 1) - i + j) ≤
      h ^ (2 * (κ + 1)) * gsSq (rowToCol R') (n - (i + 1)) ^ (κ + 1)) :
    BlockStep h κ (n - (κ + 1) - i) (n - (i + 1)) (n - i) (n - (i + (κ + 1)))
      (rowToCol R) (rowToCol R') := by
  set a : ℕ := n - (κ + 1) - i
  have ha_s : a + κ = n - (i + 1) := by omega
  have ha_t : a + (κ + 1) = n - i := by omega
  have ha_u : a = n - (i + (κ + 1)) := by omega
  obtain ⟨U, hU, hEq⟩ := hblk.exists_blockUnimodular hR
  have hstep := dualBlockStep_of_gsSq_prod hR hh hU (by
    rw [← hEq, ha_s]
    exact hdual)
  rw [← hEq, ha_s, ha_t] at hstep
  simpa [ha_u] using hstep

/-- Row-major dual `BlockStep` with fixed-point Cholesky `(1 ± η)` slack absorber and exact
`BackwardSweep.succ` indices. -/
theorem rowDualBlockStep_backward_of_fp_approx {n κ i : ℕ} {h η : ℝ}
    {R R' : Fin n → Fin n → ℤ} {D : ℕ → ℝ}
    (hi : i + (κ + 1) ≤ n) (hR : (rowToCol R).det ≠ 0) (hh : 0 < h) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hblk : SameRowBlock (n - (κ + 1) - i) (κ + 1) R R')
    (hD_lo : ∀ j < κ + 1,
      (1 - η) * gsSq (rowToCol R') (n - (κ + 1) - i + j) ≤ D (n - (κ + 1) - i + j))
    (hD_hi : ∀ j < κ + 1,
      D (n - (κ + 1) - i + j) ≤ (1 + η) * gsSq (rowToCol R') (n - (κ + 1) - i + j))
    (hfp : ∏ j ∈ Finset.range (κ + 1), D (n - (κ + 1) - i + j) ≤
      h ^ (2 * (κ + 1)) * D (n - (i + 1)) ^ (κ + 1)) :
    BlockStep (h * Real.sqrt ((1 + η) / (1 - η))) κ
      (n - (κ + 1) - i) (n - (i + 1)) (n - i) (n - (i + (κ + 1)))
      (rowToCol R) (rowToCol R') := by
  set a : ℕ := n - (κ + 1) - i
  have ha_s : a + κ = n - (i + 1) := by omega
  have ha_t : a + (κ + 1) = n - i := by omega
  have ha_u : a = n - (i + (κ + 1)) := by omega
  obtain ⟨U, hU, hEq⟩ := hblk.exists_blockUnimodular hR
  have hstep := dualBlockStep_of_fp_approx hR hh hη0 hη1 hU
    (by rw [← hEq]; exact hD_lo)
    (by rw [← hEq]; exact hD_hi)
    (by rw [ha_s]; exact hfp)
  rw [← hEq, ha_s, ha_t] at hstep
  simpa [ha_u] using hstep

/-! ## Monotonicity in Block Factor `h` and `logb`-Free Tour-Count Discharge -/

theorem BlockStep.mono_h {n κ a s t u : ℕ} {h₁ h₂ : ℝ} {C C' : Basis n}
    (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) (H : BlockStep h₁ κ a s t u C C') :
    BlockStep h₂ κ a s t u C C' where
  same := H.same
  outside := H.outside
  gain := by
    have hlog : Real.log h₁ ≤ Real.log h₂ := Real.log_le_log hh₁ hle
    linarith [H.gain]

theorem ForwardSweep.mono_h {n κ m : ℕ} {h₁ h₂ : ℝ} {C C' : Basis n}
    (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) (H : ForwardSweep h₁ κ m C C') :
    ForwardSweep h₂ κ m C C' := by
  induction H with
  | zero C => exact .zero C
  | succ _ hstep ih => exact .succ ih (BlockStep.mono_h hh₁ hle hstep)

theorem BackwardSweep.mono_h {n κ m : ℕ} {h₁ h₂ : ℝ} {C C' : Basis n}
    (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) (H : BackwardSweep h₁ κ m C C') :
    BackwardSweep h₂ κ m C C' := by
  induction H with
  | zero C => exact .zero C
  | succ _ hstep ih => exact .succ ih (BlockStep.mono_h hh₁ hle hstep)

theorem DBKZRun.mono_h {n κ N : ℕ} {h₁ h₂ : ℝ} {C C' : Basis n}
    (hh₁ : 0 < h₁) (hle : h₁ ≤ h₂) (H : DBKZRun h₁ κ N C C') :
    DBKZRun h₂ κ N C C' := by
  induction H with
  | zero C => exact .zero C
  | succ _ htour ih =>
    rcases htour with ⟨mid, hfwd, hbwd⟩
    exact .succ ih ⟨mid, ForwardSweep.mono_h hh₁ hle hfwd, BackwardSweep.mono_h hh₁ hle hbwd⟩

/-! ## Interleaved Full-Basis LLL Composition (`vol C'' j ≤ vol C' j`) -/

/-- Any leading-volume inequality on `j ≤ n` extends automatically to all `j : ℕ`
(since `vol C j = 1` for `j > n`). -/
theorem vol_le_all_of_le_n {n : ℕ} {C C' : Basis n}
    (hvol : ∀ j ≤ n, vol C' j ≤ vol C j) (j : ℕ) :
    vol C' j ≤ vol C j := by
  by_cases hj : j ≤ n
  · exact hvol j hj
  · simp [vol, intVol, hj]

/-- Compose a `BlockStep` with any subsequent lattice-preserving, leading-volume-nonincreasing
pass (such as full-basis LLL: size reductions preserve `vol` and Lovász swaps only decrease
`vol`), preserving `BlockStep` with the exact same block factor `h`. -/
theorem BlockStep.comp_monotone_vol {n κ a s t u : ℕ} {h : ℝ} {C C' C'' : Basis n}
    (hC : C.det ≠ 0)
    (H : BlockStep h κ a s t u C C')
    (hsame : SameLattice C' C'')
    (hvol : ∀ j ≤ n, vol C'' j ≤ vol C' j) :
    BlockStep h κ a s t u C C'' where
  same := H.same.trans hsame
  outside := fun j hj hout => by
    have hC'' : C''.det ≠ 0 := (H.same.trans hsame).det_ne_zero hC
    have hlog : logVol C'' j ≤ logVol C' j :=
      Real.log_le_log (vol_pos hC'' j) (hvol j hj)
    exact hlog.trans (H.outside j hj hout)
  gain := by
    have hC'' : C''.det ≠ 0 := (H.same.trans hsame).det_ne_zero hC
    have hlog : logVol C'' s ≤ logVol C' s :=
      Real.log_le_log (vol_pos hC'' s) (vol_le_all_of_le_n hvol s)
    exact hlog.trans H.gain

/-- Row-major specialization of `BlockStep.comp_monotone_vol`. -/
theorem BlockStep.comp_row_monotone_vol {n κ a s t u : ℕ} {h : ℝ}
    {C : Basis n} {R' R'' : Fin n → Fin n → ℤ}
    (hC : C.det ≠ 0)
    (H : BlockStep h κ a s t u C (rowToCol R'))
    (hsame : SameRowLat R' R'')
    (hvol : ∀ j ≤ n, vol (rowToCol R'') j ≤ vol (rowToCol R') j) :
    BlockStep h κ a s t u C (rowToCol R'') := by
  have hR' : (rowToCol R').det ≠ 0 := H.same.det_ne_zero hC
  have hlat : SameLattice (rowToCol R') (rowToCol R'') :=
    sameLattice_rowToCol_of_sameRowLat hR' (by simpa [rowToCol] using hsame)
  exact BlockStep.comp_monotone_vol hC H hlat hvol

/-- Prepend an initial full-basis LLL pass (`SameLattice B C₀` and `∀ j ≤ n, vol C₀ j ≤ vol B j`)
before a `DBKZRun h κ N C₀ C` + final block-0 step `C → D`, yielding `HermiteShortVector` for `B`
with unchanged tour count `N` and factor `(1 + ε) * h^((n-1)/κ)`. -/
theorem hermiteShortVector_of_dbkz_after_lll {p n κ N Bexp L a b_den : ℕ} {h ε : ℝ}
    {B C₀ C D : Basis n}
    (hh : 1 ≤ h) (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n)
    (hin : RiscvDimensionInput p B) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hlll_same : SameLattice B C₀)
    (hlll_vol : ∀ j ≤ n, vol C₀ j ≤ vol B j)
    (hB : (25 : ℝ) * (n : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits p) ^ 2 ≤ ((2 : ℝ) ^ Bexp) ^ 2)
    (hL : (n : ℝ) * (Bexp : ℝ) ≤ ε * (2 : ℝ) ^ L)
    (hN : 7 * (L : ℝ) * (4 * (κ : ℝ) * ((κ : ℝ) + 1) + (n : ℝ) ^ 2) ≤
      40 * (N : ℝ) * (κ : ℝ) * ((κ : ℝ) + 1))
    (hrun : DBKZRun h κ N C₀ C)
    (hfinal : BlockStep h κ 0 1 0 (κ + 1) C D)
    (hγ : (1 + ε) * h ^ (((n : ℝ) - 1) / (κ : ℝ)) ≤ (a : ℝ) / (b_den : ℝ)) :
    HermiteShortVector a b_den B (fun i => D i ⟨0, by omega⟩) := by
  set b : ℝ := Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p
  have hb : 1 ≤ b := by
    have h1n : (1 : ℝ) ≤ Real.sqrt n := by
      rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ n)
    have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ riscvDimensionEntryBits p := one_le_pow₀ one_le_two
    exact one_le_mul_of_one_le_of_one_le h1n h2p
  have hcols : ∀ j : Fin n, (squaredNorm (fun i => B i j) : ℝ) ≤ b ^ 2 := by
    intro j
    have hfit := squaredNorm_le_of_entriesFit hin.2 j
    have hb2 : b ^ 2 = (n : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits p) ^ 2 := by
      simp only [b, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    linarith
  have hC₀ : C₀.det ≠ 0 := hlll_same.det_ne_zero hin.1
  have hstart_nn : 0 ≤ 2 * Real.log b := mul_nonneg zero_le_two (Real.log_nonneg hb)
  have hnear₀ : ∀ t ≤ n, κ + 1 ≤ t → Near h κ (2 * Real.log b) C₀ t := by
    intro t ht _
    have hdev_le : dev C₀ t ≤ dev B t := by
      unfold dev
      rw [logVol_n_eq_of_sameLattice hlll_same]
      have hlog : logVol C₀ t ≤ logVol B t := Real.log_le_log (vol_pos hC₀ t) (hlll_vol t ht)
      linarith
    exact hdev_le.trans (near_start hh hin.1 hb hcols t ht)
  obtain ⟨hs1, hnearC⟩ := dbkz_run_contract hκ hn hstart_nn hnear₀ hrun
  have hsame : SameLattice B D := (hlll_same.trans hs1).trans hfinal.same
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh
  have hγ_pos : 0 < (1 + ε) * h ^ (((n : ℝ) - 1) / (κ : ℝ)) := by positivity
  apply hermiteShortVector_of_logVol_one (by omega) hin.1 hsame hγ_pos hγ
  have hstep := final_step_logVol_one hκ hn
    (mul_nonneg (pow_nonneg (one_sub_xi_nonneg n κ) N) hstart_nn)
    (hnearC (κ + 1) hn le_rfl) hfinal
  have hvoln : logVol C n = logVol B n := logVol_n_eq_of_sameLattice (hlll_same.trans hs1)
  have h5b_le : 5 * b ≤ (2 : ℝ) ^ Bexp := by
    have hsq : (5 * b) ^ 2 =
        25 * (n : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits p) ^ 2 := by
      simp only [b, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    have h2B : (0 : ℝ) < (2 : ℝ) ^ Bexp := pow_pos (by norm_num) Bexp
    nlinarith [sq_nonneg ((2 : ℝ) ^ Bexp - 5 * b)]
  have htours := tours_suffice_sharp hκ hn hb h0 h1 h5b_le hL hN
  calc logVol D 1
      ≤ ((n : ℝ) - 1) / (κ : ℝ) * (2 * Real.log h) +
          (1 - xi n κ) ^ N * (2 * Real.log b) * (n : ℝ) + logVol C n / (n : ℝ) := hstep
    _ = 2 * (((n : ℝ) - 1) / (κ : ℝ) * Real.log h + (1 - xi n κ) ^ N * Real.log b * (n : ℝ)) +
          logVol B n / (n : ℝ) := by rw [hvoln]; ring
    _ ≤ 2 * (((n : ℝ) - 1) / (κ : ℝ) * Real.log h + Real.log (1 + ε)) +
          logVol B n / (n : ℝ) := by linarith
    _ = 2 * Real.log ((1 + ε) * h ^ (((n : ℝ) - 1) / (κ : ℝ))) + logVol B n / (n : ℝ) := by
          rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hh_pos _).ne', Real.log_rpow hh_pos]
          ring

/-- Pure-arithmetic discharge for `hermiteShortVector_of_dbkz_input`'s nested `Real.logb 2`
tour-count bound: supply integer upper exponents `B` (`5 * √n * 2^bits ≤ 2^B`) and `L`
(`n * B / ε ≤ 2^L`), then check `2 * n^2 * L ≤ κ^2 * N` with `norm_num`. -/
theorem dbkz_tours_bound_of_pow2 {p n κ N B L : ℕ} {ε : ℝ}
    (hκ : 1 ≤ κ) (hn : 1 ≤ n) (h0 : 0 < ε)
    (hB : (25 : ℝ) * (n : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits p) ^ 2 ≤ ((2 : ℝ) ^ B) ^ 2)
    (hL : (n : ℝ) * (B : ℝ) ≤ ε * (2 : ℝ) ^ L)
    (hN : 2 * (n : ℝ) ^ 2 * (L : ℝ) ≤ (κ : ℝ) ^ 2 * (N : ℝ)) :
    2 * (n : ℝ) ^ 2 / (κ : ℝ) ^ 2 *
      Real.logb 2 ((n : ℝ) * Real.logb 2 (5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p)) / ε) ≤
      (N : ℝ) := by
  have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast hκ
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h5b_pos : (0 : ℝ) < 5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p) := by positivity
  have h5b_le : 5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p) ≤ (2 : ℝ) ^ B := by
    have hsq : (5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p)) ^ 2 =
        25 * (n : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits p) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    have h2B : (0 : ℝ) < (2 : ℝ) ^ B := pow_pos (by norm_num) B
    nlinarith [sq_nonneg ((2 : ℝ) ^ B - 5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p))]
  have hlog1 : Real.logb 2 (5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p)) ≤ (B : ℝ) := by
    calc Real.logb 2 (5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p))
        ≤ Real.logb 2 ((2 : ℝ) ^ B) := Real.logb_le_logb_of_le one_lt_two h5b_pos h5b_le
      _ = (B : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have h1_le_5b : (2 : ℝ) ≤ 5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p) := by
    have hsq : (1 : ℝ) ≤ Real.sqrt n := by rw [Real.one_le_sqrt]; exact_mod_cast hn
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ riscvDimensionEntryBits p := one_le_pow₀ one_le_two
    have hmul : (1 : ℝ) ≤ Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p :=
      one_le_mul_of_one_le_of_one_le hsq hpow
    linarith
  have hlog1_pos : (0 : ℝ) < Real.logb 2 (5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p)) := by
    have hge1 : (1 : ℝ) ≤ Real.logb 2 (5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p)) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two h5b_pos]
      simpa using h1_le_5b
    linarith
  have harg_le : (n : ℝ) * Real.logb 2 (5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p)) / ε ≤
      (2 : ℝ) ^ L := by
    rw [div_le_iff₀ h0]
    calc (n : ℝ) * Real.logb 2 (5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p))
        ≤ (n : ℝ) * (B : ℝ) := mul_le_mul_of_nonneg_left hlog1 hn_pos.le
      _ ≤ ε * (2 : ℝ) ^ L := hL
      _ = (2 : ℝ) ^ L * ε := mul_comm _ _
  have hlog2 :
      Real.logb 2 ((n : ℝ) * Real.logb 2 (5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p)) / ε) ≤
        (L : ℝ) := by
    calc Real.logb 2 ((n : ℝ) * Real.logb 2 (5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p)) / ε)
        ≤ Real.logb 2 ((2 : ℝ) ^ L) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) harg_le
      _ = (L : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  calc 2 * (n : ℝ) ^ 2 / (κ : ℝ) ^ 2 *
        Real.logb 2 ((n : ℝ) * Real.logb 2 (5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p)) / ε)
      ≤ 2 * (n : ℝ) ^ 2 / (κ : ℝ) ^ 2 * (L : ℝ) :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
    _ = (2 * (n : ℝ) ^ 2 * (L : ℝ)) / (κ : ℝ) ^ 2 := by ring
    _ ≤ (N : ℝ) := (div_le_iff₀ (pow_pos hκ_pos 2)).mpr (by linarith)

/-- Direct `RiscvDimensionInput` row-major Dual-BKZ certificate with `Real.logb`-free
tour-count verification. -/
theorem rowDBKZ_certificate_input {p n κ N B L a b_den : ℕ} {h ε : ℝ}
    {B₀ : Basis n} {R_mid R_out : Fin n → Fin n → ℤ}
    (hh : 1 ≤ h) (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n)
    (hin : RiscvDimensionInput p B₀) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hB : (25 : ℝ) * (n : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits p) ^ 2 ≤ ((2 : ℝ) ^ B) ^ 2)
    (hL : (n : ℝ) * (B : ℝ) ≤ ε * (2 : ℝ) ^ L)
    (hN : 2 * (n : ℝ) ^ 2 * (L : ℝ) ≤ (κ : ℝ) ^ 2 * (N : ℝ))
    (hrun : DBKZRun h κ N B₀ (rowToCol R_mid))
    (hfinal : BlockStep h κ 0 1 0 (κ + 1) (rowToCol R_mid) (rowToCol R_out))
    (hγ : (1 + ε) * h ^ (((n : ℝ) - 1) / (κ : ℝ)) ≤ (a : ℝ) / (b_den : ℝ)) :
    HermiteShortVector a b_den B₀ (R_out ⟨0, by omega⟩) :=
  hermiteShortVector_of_dbkz_input hh hκ hn hin h0 h1
    (dbkz_tours_bound_of_pow2 hκ (by omega) h0 hB hL hN)
    hrun hfinal hγ

/-- Direct `RiscvDimensionInput` row-major Dual-BKZ certificate with an initial full-basis LLL pass
and `Real.logb`-free tour-count verification. -/
theorem rowDBKZ_after_lll_certificate_input {p n κ N B L a b_den : ℕ} {h ε : ℝ}
    {B₀ : Basis n} {R₀ R_mid R_out : Fin n → Fin n → ℤ}
    (hh : 1 ≤ h) (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n)
    (hin : RiscvDimensionInput p B₀) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hlll_same : SameRowLat (fun i j => B₀ j i) R₀)
    (hlll_vol : ∀ j ≤ n, vol (rowToCol R₀) j ≤ vol B₀ j)
    (hB : (25 : ℝ) * (n : ℝ) * ((2 : ℝ) ^ riscvDimensionEntryBits p) ^ 2 ≤ ((2 : ℝ) ^ B) ^ 2)
    (hL : (n : ℝ) * (B : ℝ) ≤ ε * (2 : ℝ) ^ L)
    (hN : 7 * (L : ℝ) * (4 * (κ : ℝ) * ((κ : ℝ) + 1) + (n : ℝ) ^ 2) ≤
      40 * (N : ℝ) * (κ : ℝ) * ((κ : ℝ) + 1))
    (hrun : DBKZRun h κ N (rowToCol R₀) (rowToCol R_mid))
    (hfinal : BlockStep h κ 0 1 0 (κ + 1) (rowToCol R_mid) (rowToCol R_out))
    (hγ : (1 + ε) * h ^ (((n : ℝ) - 1) / (κ : ℝ)) ≤ (a : ℝ) / (b_den : ℝ)) :
    HermiteShortVector a b_den B₀ (R_out ⟨0, by omega⟩) :=
  hermiteShortVector_of_dbkz_after_lll (Bexp := B) hh hκ hn hin h0 h1
    (sameLattice_rowToCol_of_sameRowLat hin.1 hlll_same) hlll_vol
    hB hL hN
    hrun hfinal hγ

end HermiteSVP.AnthropicLattice.FPDBKZ
