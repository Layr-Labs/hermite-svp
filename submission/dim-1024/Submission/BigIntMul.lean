import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic
import RiscvArtifact
import RiscvMachine
import Submission.BigIntLeaf2

section Submission_AnthropicLattice_FPDBKZBridge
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
theorem hermiteShortVector_of_dbkz_after_lll {p n κ N a b_den : ℕ} {h ε : ℝ}
    {B C₀ C D : Basis n}
    (hh : 1 ≤ h) (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n)
    (hin : RiscvDimensionInput p B) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hlll_same : SameLattice B C₀)
    (hlll_vol : ∀ j ≤ n, vol C₀ j ≤ vol B j)
    (hN : Real.log ((n : ℝ) * Real.log (5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p)) /
      Real.log (1 + ε)) ≤
      (N : ℝ) * (4 * ((κ : ℝ) + 1) * (κ : ℝ) /
        ((n : ℝ) ^ 2 + 4 * ((κ : ℝ) + 1) * (κ : ℝ))))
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
  have hN' : Real.log ((n : ℝ) * Real.log (5 * b) / Real.log (1 + ε)) ≤
      (N : ℝ) * (4 * ((κ : ℝ) + 1) * (κ : ℝ) /
        ((n : ℝ) ^ 2 + 4 * ((κ : ℝ) + 1) * (κ : ℝ))) := by
    simpa only [b] using hN
  have htours := tours_suffice_sharp hκ hn hb h0 h1 hN'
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
theorem rowDBKZ_after_lll_certificate_input {p n κ N a b_den : ℕ} {h ε : ℝ}
    {B₀ : Basis n} {R₀ R_mid R_out : Fin n → Fin n → ℤ}
    (hh : 1 ≤ h) (hκ : 1 ≤ κ) (hn : κ + 1 ≤ n)
    (hin : RiscvDimensionInput p B₀) (h0 : 0 < ε) (h1 : ε ≤ 1)
    (hlll_same : SameRowLat (fun i j => B₀ j i) R₀)
    (hlll_vol : ∀ j ≤ n, vol (rowToCol R₀) j ≤ vol B₀ j)
    (hN : Real.log ((n : ℝ) * Real.log (5 * (Real.sqrt n * (2 : ℝ) ^ riscvDimensionEntryBits p)) /
      Real.log (1 + ε)) ≤
      (N : ℝ) * (4 * ((κ : ℝ) + 1) * (κ : ℝ) /
        ((n : ℝ) ^ 2 + 4 * ((κ : ℝ) + 1) * (κ : ℝ))))
    (hrun : DBKZRun h κ N (rowToCol R₀) (rowToCol R_mid))
    (hfinal : BlockStep h κ 0 1 0 (κ + 1) (rowToCol R_mid) (rowToCol R_out))
    (hγ : (1 + ε) * h ^ (((n : ℝ) - 1) / (κ : ℝ)) ≤ (a : ℝ) / (b_den : ℝ)) :
    HermiteShortVector a b_den B₀ (R_out ⟨0, by omega⟩) :=
  hermiteShortVector_of_dbkz_after_lll hh hκ hn hin h0 h1
    (sameLattice_rowToCol_of_sameRowLat hin.1 hlll_same) hlll_vol
    hN hrun hfinal hγ

end HermiteSVP.AnthropicLattice.FPDBKZ
end Submission_AnthropicLattice_FPDBKZBridge

section Submission_Blichfeldt1914

/-!
# Blichfeldt's 1914 Upper Bound on Hermite's Constant (Real Full-Rank Lattices)

For every `k ≥ 1` and every real matrix `B : Matrix (Fin k) (Fin k) ℝ` with `B.det ≠ 0`,
there exists a nonzero integer vector `c : Fin k → ℤ` such that the lattice vector
`v = B.mulVec (fun i => (c i : ℝ))` satisfies
```
  ‖v‖² ≤ (2 / π) * Γ(k / 2 + 2) ^ (2 / k) * |B.det| ^ (2 / k).
```
Applying this to projected sublattices yields certified Hermite bounds for every
dimension `k ≥ 1` (e.g., `√γ_8 ≤ 1.4516`, `√γ_16 ≤ 1.7759`, `√γ_32 ≤ 2.2733`,
`√γ_40 ≤ 2.4811`, `√γ_64 ≤ 3.0137`).
-/

namespace HermiteSVP.Blichfeldt

open MeasureTheory MeasureTheory.Measure ENNReal Real Set Filter Module
open scoped Pointwise BigOperators

/-- Elementary layer-cake integral of the Blichfeldt bump `max(0, 1 - ‖y‖² / R²)`
over `EuclideanSpace ℝ (Fin k)`. -/
private theorem lintegral_blichfeldt_bump {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y : EuclideanSpace ℝ (Fin k), ENNReal.ofReal (max 0 (1 - ‖y‖ ^ 2 / R ^ 2)) =
      ENNReal.ofReal (R ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 2))) := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let f : EuclideanSpace ℝ (Fin k) → ℝ := fun y => max 0 (1 - ‖y‖ ^ 2 / R ^ 2)
  have hf_nn : 0 ≤ᵐ[volume] f := Eventually.of_forall fun y => le_max_left 0 _
  have hf_cont : Continuous f := by fun_prop
  have hf_mble : AEMeasurable f volume := hf_cont.aemeasurable
  rw [lintegral_eq_lintegral_meas_le volume hf_nn hf_mble]
  have hmeas : ∀ t : ℝ, 0 < t →
      volume {a : EuclideanSpace ℝ (Fin k) | t ≤ f a} =
        if t ≤ 1 then
          ENNReal.ofReal ((R * √(1 - t)) ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 1)))
        else 0 := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · rw [ite_eq_left ht1]
      have hset : {a : EuclideanSpace ℝ (Fin k) | t ≤ f a} =
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) (R * √(1 - t)) := by
        ext a
        simp only [mem_ofPred_eq, f, Metric.mem_closedBall, dist_zero_right, le_max_iff,
          not_le.mpr ht, false_or]
        have hr_nn : 0 ≤ R * √(1 - t) := by positivity
        constructor
        · intro h
          have h1 : ‖a‖ ^ 2 ≤ R ^ 2 * (1 - t) := by
            have := (div_le_iff₀ (sq_pos_of_pos hR)).mp (by linarith : ‖a‖ ^ 2 / R ^ 2 ≤ 1 - t)
            linarith
          have hsq : (R * √(1 - t)) ^ 2 = R ^ 2 * (1 - t) := by
            rw [mul_pow, sq_sqrt (by linarith)]
          nlinarith [norm_nonneg a]
        · intro h
          have h1 : ‖a‖ ^ 2 ≤ (R * √(1 - t)) ^ 2 := by nlinarith [norm_nonneg a]
          rw [mul_pow, sq_sqrt (by linarith)] at h1
          have : ‖a‖ ^ 2 / R ^ 2 ≤ 1 - t := (div_le_iff₀ (sq_pos_of_pos hR)).mpr (by linarith)
          linarith
      rw [hset, EuclideanSpace.volume_closedBall]
      simp only [Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    · rw [ite_eq_right ht1]
      have hset : {a : EuclideanSpace ℝ (Fin k) | t ≤ f a} = ∅ := by
        ext a
        simp only [mem_ofPred_eq, f, mem_empty_iff_false, iff_false, not_le]
        apply max_lt (by linarith)
        have : 0 ≤ ‖a‖ ^ 2 / R ^ 2 := by positivity
        linarith
      rw [hset, measure_empty]
  have hcongr : ∫⁻ t in Ioi 0, volume {a : EuclideanSpace ℝ (Fin k) | t ≤ f a} =
      ∫⁻ t in Ioc 0 1,
        ENNReal.ofReal ((R * √(1 - t)) ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 1))) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    congr 1; ext t
    by_cases h0 : 0 < t
    · simp only [indicator_of_mem (mem_Ioi.mpr h0), hmeas t h0]
      by_cases h1 : t ≤ 1
      · simp only [ite_eq_left h1, indicator_of_mem (mem_Ioc.mpr ⟨h0, h1⟩)]
      · simp only [ite_eq_right h1, indicator_of_notMem (fun hm => h1 (mem_Ioc.mp hm).2)]
    · simp only [indicator_of_notMem (fun hm => h0 (mem_Ioi.mp hm)),
        indicator_of_notMem (fun hm => h0 (mem_Ioc.mp hm).1)]
  rw [hcongr]
  have hconst_nn : 0 ≤ R ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 1)) := by
    have : 0 < Gamma ((k : ℝ) / 2 + 1) := Gamma_pos_of_pos (by positivity)
    positivity
  have hpull : ∀ t ∈ Ioc (0 : ℝ) 1,
      ENNReal.ofReal ((R * √(1 - t)) ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 1))) =
        ENNReal.ofReal (R ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 1))) *
          ENNReal.ofReal ((1 - t) ^ ((k : ℝ) / 2)) := by
    intro t ht
    rw [← ENNReal.ofReal_mul hconst_nn]
    congr 1
    rw [mul_pow, sqrt_eq_rpow, ← Real.rpow_natCast ((1 - t) ^ (1 / 2)),
      ← Real.rpow_mul (by linarith [ht.2])]
    have hexp : (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 := by ring
    rw [hexp]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioc hpull, lintegral_const_mul _ (by fun_prop)]
  have hint_eq : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((1 - t) ^ ((k : ℝ) / 2)) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..1, (1 - t) ^ ((k : ℝ) / 2)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcont : ContinuousOn (fun t : ℝ => (1 - t) ^ ((k : ℝ) / 2)) (Icc 0 1) :=
      ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun x _ => Or.inr (by positivity)
    rw [ofReal_integral_eq_lintegral_ofReal
      (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
        Real.rpow_nonneg (by linarith [ht.2]) _)]
  rw [hint_eq]
  have hcalc : ∫ t in (0 : ℝ)..1, (1 - t) ^ ((k : ℝ) / 2) = ((k : ℝ) / 2 + 1)⁻¹ := by
    have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ ((k : ℝ) / 2)) 1
      (a := (0 : ℝ)) (b := 1)
    simp only [sub_self, sub_zero] at hsub
    rw [hsub, integral_rpow (Or.inl (by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity] : (-1 : ℝ) < (k : ℝ) / 2))]
    rw [Real.zero_rpow (by positivity), Real.one_rpow, sub_zero, one_div]
  rw [hcalc, ← ENNReal.ofReal_mul hconst_nn]
  congr 1
  have hgam : Gamma ((k : ℝ) / 2 + 2) = ((k : ℝ) / 2 + 1) * Gamma ((k : ℝ) / 2 + 1) := by
    rw [show (k : ℝ) / 2 + 2 = ((k : ℝ) / 2 + 1) + 1 by ring,
      Gamma_add_one (by positivity)]
  rw [hgam]
  have hgp : Gamma ((k : ℝ) / 2 + 1) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hkp : (k : ℝ) / 2 + 1 ≠ 0 := by positivity
  field_simp [hgp, hkp]

/-- Pointwise Blichfeldt sum bound: if every distinct pair in `L` has squared distance `≥ 2 * R²`,
then for every `x`, `∑' v ∈ L, max(0, 1 - ‖x + v‖² / R²) ≤ 1`. -/
private theorem blichfeldt_tsum_le_one {k : ℕ} {R : ℝ} (hR : 0 < R)
    (L : AddSubgroup (EuclideanSpace ℝ (Fin k)))
    (hsep : ∀ v ∈ L, v ≠ 0 → 2 * R ^ 2 ≤ ‖v‖ ^ 2)
    (hfin : ∀ x : EuclideanSpace ℝ (Fin k),
      {v : L | ‖x + (v : EuclideanSpace ℝ (Fin k))‖ < R}.Finite)
    (x : EuclideanSpace ℝ (Fin k)) :
    (∑' v : L, ENNReal.ofReal (max 0 (1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2))) ≤ 1 := by
  let S : Finset L := (hfin x).toFinset
  have hsupp : ∀ v : L, v ∉ S →
      ENNReal.ofReal (max 0 (1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2)) = 0 := by
    intro v hv
    have hge : R ≤ ‖x + (v : EuclideanSpace ℝ (Fin k))‖ := by
      simpa [S, Set.Finite.mem_toFinset, not_lt] using hv
    have hsq : R ^ 2 ≤ ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by nlinarith
    have hle : 1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2 ≤ 0 := by
      have : 1 ≤ ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2 :=
        (one_le_div (sq_pos_of_pos hR)).mpr hsq
      linarith
    rw [max_eq_left hle, ENNReal.ofReal_zero]
  rw [tsum_eq_sum hsupp]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_left 0 _)]
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  by_cases hempty : S = ∅
  · simp [hempty]
  have hm_pos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
  have hmax : ∀ v ∈ S,
      max 0 (1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2) =
        1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2 := by
    intro v hv
    have hlt : ‖x + (v : EuclideanSpace ℝ (Fin k))‖ < R := by
      simpa [S, Set.Finite.mem_toFinset] using hv
    have hsq : ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ R ^ 2 := by
      nlinarith [norm_nonneg (x + (v : EuclideanSpace ℝ (Fin k)))]
    exact max_eq_right (by have := (div_le_one (sq_pos_of_pos hR)).mpr hsq; linarith)
  rw [Finset.sum_congr rfl hmax]
  let w : L → EuclideanSpace ℝ (Fin k) := fun v => x + (v : EuclideanSpace ℝ (Fin k))
  have hpair : ∀ v ∈ S, ∀ u ∈ S,
      (if v = u then (0 : ℝ) else 2 * R ^ 2) ≤ ‖w v - w u‖ ^ 2 := by
    intro v _ u _
    by_cases hvu : v = u
    · simp [hvu]
    · rw [ite_eq_right hvu]
      have hdiff : w v - w u = ((v - u : L) : EuclideanSpace ℝ (Fin k)) := by
        simp only [w, AddSubgroup.coe_sub]; abel
      rw [hdiff]
      exact hsep _ (v - u).property (by
        intro hz; apply hvu; exact sub_eq_zero.mp (Subtype.ext hz))
  have hsum_lb : (S.card : ℝ) * ((S.card : ℝ) - 1) * (2 * R ^ 2) ≤
      ∑ v ∈ S, ∑ u ∈ S, ‖w v - w u‖ ^ 2 := by
    calc (S.card : ℝ) * ((S.card : ℝ) - 1) * (2 * R ^ 2)
        = ∑ v ∈ S, ∑ u ∈ S, (if v = u then (0 : ℝ) else 2 * R ^ 2) := by
          have hi : ∀ v ∈ S, (∑ u ∈ S, (if v = u then (0 : ℝ) else 2 * R ^ 2)) =
              ((S.card : ℝ) - 1) * (2 * R ^ 2) := by
            intro v hv
            rw [Finset.sum_ite, Finset.sum_const_zero, zero_add,
              Finset.sum_const, nsmul_eq_mul]
            have hfilt : (S.filter (fun u => ¬v = u)).card = S.card - 1 := by
              have h1 : S.filter (fun u => ¬v = u) = S.erase v := by
                ext u; simp [Finset.mem_erase, eq_comm, and_comm]
              rw [h1, Finset.card_erase_of_mem hv]
            rw [hfilt, Nat.cast_sub (Finset.one_le_card.mpr ⟨v, hv⟩), Nat.cast_one]
          rw [Finset.sum_congr rfl hi, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ v ∈ S, ∑ u ∈ S, ‖w v - w u‖ ^ 2 :=
          Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun u hu => hpair v hv u hu
  have hsum_ub : ∑ v ∈ S, ∑ u ∈ S, ‖w v - w u‖ ^ 2 ≤
      2 * (S.card : ℝ) * ∑ v ∈ S, ‖w v‖ ^ 2 := by
    have hexpand : ∀ v u : L,
        ‖w v - w u‖ ^ 2 = ‖w v‖ ^ 2 + ‖w u‖ ^ 2 - 2 * @inner ℝ _ _ (w v) (w u) := by
      intro v u; rw [norm_sub_sq_real]; ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul]
    have hinner : ∑ v ∈ S, ∑ u ∈ S, 2 * @inner ℝ _ _ (w v) (w u) =
        2 * ‖∑ v ∈ S, w v‖ ^ 2 := by
      simp_rw [← Finset.mul_sum]; congr 1
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl fun v _ => (inner_sum S w (w v)).symm
    have hinner_nn : 0 ≤ ∑ v ∈ S, ∑ u ∈ S, 2 * @inner ℝ _ _ (w v) (w u) := by
      rw [hinner]; positivity
    have hswap : ∑ v ∈ S, ∑ u ∈ S, ‖w u‖ ^ 2 = (S.card : ℝ) * ∑ u ∈ S, ‖w u‖ ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hsum1 : ∑ v ∈ S, ((S.card : ℝ) * ‖w v‖ ^ 2) = (S.card : ℝ) * ∑ v ∈ S, ‖w v‖ ^ 2 := by
      rw [Finset.mul_sum]
    linarith
  have hsum_sq : ((S.card : ℝ) - 1) * R ^ 2 ≤ ∑ v ∈ S, ‖w v‖ ^ 2 := by
    have hcomb : (S.card : ℝ) * ((S.card : ℝ) - 1) * (2 * R ^ 2) ≤
        2 * (S.card : ℝ) * ∑ v ∈ S, ‖w v‖ ^ 2 := hsum_lb.trans hsum_ub
    nlinarith
  have hrew : ∑ v ∈ S, (1 - ‖w v‖ ^ 2 / R ^ 2) =
      (S.card : ℝ) - (∑ v ∈ S, ‖w v‖ ^ 2) / R ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
  rw [hrew]
  have hdiv : (S.card : ℝ) - 1 ≤ (∑ v ∈ S, ‖w v‖ ^ 2) / R ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hR)).mpr hsum_sq
  linarith

/-- **Blichfeldt's 1914 Theorem** for any full-rank real lattice `B ∈ GL_k(ℝ)`. -/
theorem blichfeldt_svp_sq {k : ℕ} (hk : 1 ≤ k) (B : Matrix (Fin k) (Fin k) ℝ)
    (hdet : B.det ≠ 0) :
    ∃ c : Fin k → ℤ, c ≠ 0 ∧
      (∑ i : Fin k, (B.mulVec (fun j => (c j : ℝ)) i) ^ 2) ≤
        (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / k) *
          (|B.det|) ^ ((2 : ℝ) / k) := by
  -- Build a Basis of EuclideanSpace ℝ (Fin k) from the columns of B
  let e : (Fin k → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm.toLinearEquiv
  have hvol_e : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin k))
  let B_lin : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    Matrix.toLin' B |>.equivOfDetNeZero (by rwa [LinearMap.det_toLin'])
  let b_pi : Module.Basis (Fin k) ℝ (Fin k → ℝ) := (Pi.basisFun ℝ (Fin k)).map B_lin
  let b : Module.Basis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) := b_pi.map e
  let L : AddSubgroup (EuclideanSpace ℝ (Fin k)) :=
    (Submodule.span ℤ (Set.range b)).toAddSubgroup
  let F : Set (EuclideanSpace ℝ (Fin k)) := ZSpan.fundamentalDomain b
  have : Countable L := by
    refine Function.Surjective.countable (f := fun c : Fin k → ℤ =>
      (⟨∑ i, c i • b i, Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ : L)) ?_
    intro ⟨y, hy⟩
    have hy' : y ∈ Submodule.span ℤ (Set.range b) := hy
    rw [Submodule.mem_span_range_iff_exists_fun] at hy'
    obtain ⟨c, hc⟩ := hy'
    exact ⟨c, Subtype.ext hc⟩
  have hfund : IsAddFundamentalDomain L F volume := ZSpan.isAddFundamentalDomain' b volume
  -- Covolume of L equals |B.det|
  have hdet_eq : |(Matrix.of b_pi).det| = |B.det| := by
    have hmat : Matrix.of b_pi = B.transpose := by
      ext i j
      simp [b_pi, B_lin, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
    rw [hmat, Matrix.det_transpose]
  have hvolF : volume F = ENNReal.ofReal |B.det| := by
    have hF_eq : F = e '' ZSpan.fundamentalDomain b_pi := by
      simpa [F, b] using (ZSpan.map_fundamentalDomain b_pi e).symm
    have hpre : e ⁻¹' F = ZSpan.fundamentalDomain b_pi := by
      rw [hF_eq]; exact Set.preimage_image_eq _ e.injective
    rw [← hvol_e.measure_preimage (ZSpan.fundamentalDomain_measurableSet b).nullMeasurableSet,
      hpre, ZSpan.volume_fundamentalDomain b_pi, hdet_eq]
  -- Define Blichfeldt threshold R0 with (2 * R0^2) = RHS
  let C : ℝ := (2 / Real.pi) * (Real.Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / k) *
      (|B.det|) ^ ((2 : ℝ) / k)
  have hC_pos : 0 < C := by
    have : 0 < Gamma ((k : ℝ) / 2 + 2) := Gamma_pos_of_pos (by positivity)
    have : 0 < |B.det| := abs_pos.mpr hdet
    positivity
  -- Discreteness: every bounded ball contains only finitely many points of L
  have hfin : ∀ (x : EuclideanSpace ℝ (Fin k)) (R : ℝ),
      {v : L | ‖x + (v : EuclideanSpace ℝ (Fin k))‖ < R}.Finite := by
    intro x R
    have hdisc : DiscreteTopology (L : Set (EuclideanSpace ℝ (Fin k))) :=
      inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range b)))
    have hclosed : IsClosed (L : Set (EuclideanSpace ℝ (Fin k))) :=
      AddSubgroup.isClosed_of_discreteTopology
    have hbdd : IsCompact (Metric.closedBall (-x) R) := isCompact_closedBall (-x) R
    have hsub_disc : IsDiscrete (Metric.closedBall (-x) R ∩ (L : Set (EuclideanSpace ℝ (Fin k)))) :=
      (isDiscrete_iff_discreteTopology.mpr hdisc).mono Set.inter_subset_right
    have hfin_set : (Metric.closedBall (-x) R ∩ (L : Set (EuclideanSpace ℝ (Fin k)))).Finite :=
      (hbdd.inter_right hclosed).finite hsub_disc
    refine (hfin_set.preimage (Subtype.coe_injective.injOn)).subset ?_
    intro v hv
    simp only [mem_ofPred_eq] at hv
    refine ⟨?_, v.property⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm]
    exact hv.le
  -- Prove by contradiction for every R > R0 = √(C/2) that ∃ v ∈ L \ {0} with ‖v‖² < 2 * R²
  have hstep : ∀ R : ℝ, 0 < R → C / 2 < R ^ 2 →
      ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ ^ 2 < 2 * R ^ 2 := by
    intro R hR hRgt
    by_contra hno
    push Not at hno
    let g : EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
      fun y => ENNReal.ofReal (max 0 (1 - ‖y‖ ^ 2 / R ^ 2))
    have hg_meas : Measurable g := by fun_prop
    have hint_eq : ∫⁻ y, g y = ∫⁻ x in F, ∑' v : L, g (v +ᵥ x) := by
      rw [hfund.lintegral_eq_tsum'' g]
      exact (lintegral_tsum fun v => (hg_meas.comp (measurable_const_vadd v)).aemeasurable).symm
    have hpt : ∀ x : EuclideanSpace ℝ (Fin k), (∑' v : L, g (v +ᵥ x)) ≤ 1 := by
      intro x
      have hcomm : ∀ v : L, g (v +ᵥ x) =
          ENNReal.ofReal (max 0 (1 - ‖x + (v : EuclideanSpace ℝ (Fin k))‖ ^ 2 / R ^ 2)) := by
        intro v; simp [g, AddSubgroup.vadd_def, add_comm]
      simp_rw [hcomm]
      exact blichfeldt_tsum_le_one hR L hno (fun x' => hfin x' R) x
    have hle : ∫⁻ y, g y ≤ volume F := by
      rw [hint_eq]
      calc ∫⁻ x in F, ∑' v : L, g (v +ᵥ x)
          ≤ ∫⁻ _x in F, (1 : ℝ≥0∞) := lintegral_mono hpt
        _ = volume F := by simp
    rw [lintegral_blichfeldt_bump hk hR, hvolF] at hle
    have hreal : R ^ k * (√π ^ k / Gamma ((k : ℝ) / 2 + 2)) ≤ |B.det| := by
      have hgp : 0 < Gamma ((k : ℝ) / 2 + 2) := Gamma_pos_of_pos (by positivity)
      exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hle
    have hgp : 0 < Gamma ((k : ℝ) / 2 + 2) := Gamma_pos_of_pos (by positivity)
    have hRk_le : R ^ k ≤ (Gamma ((k : ℝ) / 2 + 2) / √π ^ k) * |B.det| := by
      have h1 : R ^ k * √π ^ k ≤ Gamma ((k : ℝ) / 2 + 2) * |B.det| := by
        have := (div_le_iff₀ hgp).mp (by rwa [mul_div_assoc'] at hreal : R ^ k * √π ^ k / Gamma ((k : ℝ) / 2 + 2) ≤ |B.det|)
        linarith
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ (by positivity : 0 < √π ^ k)).mpr h1
    have hpow : (R ^ 2) ^ k ≤ (C / 2) ^ k := by
      have hL : (R ^ 2) ^ k = (R ^ k) ^ 2 := by ring
      have hR_eq : (C / 2) ^ k = ((Gamma ((k : ℝ) / 2 + 2) / √π ^ k) * |B.det|) ^ 2 := by
        have hC2 : C / 2 = (1 / Real.pi) * (Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / k) *
            (|B.det|) ^ ((2 : ℝ) / k) := by dsimp [C]; ring
        rw [hC2, mul_pow, mul_pow, mul_pow, div_pow]
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
        have hg_pow : ((Gamma ((k : ℝ) / 2 + 2)) ^ ((2 : ℝ) / k)) ^ k =
            Gamma ((k : ℝ) / 2 + 2) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hgp.le, div_mul_cancel₀ _ hk0]; norm_cast
        have hd_pow : ((|B.det|) ^ ((2 : ℝ) / k)) ^ k = |B.det| ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ _ hk0]; norm_cast
        have hpi_pow : (√π ^ k) ^ 2 = Real.pi ^ k := by
          rw [← pow_mul, mul_comm, pow_mul, sq_sqrt pi_nonneg]
        rw [hg_pow, hd_pow, div_pow (Gamma ((k : ℝ) / 2 + 2)) (√π ^ k) 2, hpi_pow, one_pow]; ring
      rw [hL, hR_eq]
      exact pow_le_pow_left₀ (by positivity) hRk_le 2
    have hlt_pow : (C / 2) ^ k < (R ^ 2) ^ k :=
      pow_lt_pow_left₀ hRgt (by positivity) (by omega)
    linarith
  -- Extract a minimizer using finiteness of L in the closed ball of radius √(2 * C)
  obtain ⟨v0, hv0_mem, hv0_ne, hv0_lt⟩ := hstep (√C) (sqrt_pos.mpr hC_pos) (by
    rw [sq_sqrt hC_pos.le]; linarith)
  have hfin_ball : {v : L | v ≠ 0 ∧ ‖(v : EuclideanSpace ℝ (Fin k))‖ < √(2 * C)}.Finite := by
    refine (hfin 0 (√(2 * C))).subset fun v hv => ?_
    simpa [zero_add] using hv.2
  let T : Finset L := hfin_ball.toFinset
  have hv0_in_T : (⟨v0, hv0_mem⟩ : L) ∈ T := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨fun h => hv0_ne (congrArg Subtype.val h), ?_⟩
    have hsq : ‖v0‖ ^ 2 < (√(2 * C)) ^ 2 := by
      rw [sq_sqrt (by positivity)]; rwa [sq_sqrt hC_pos.le] at hv0_lt
    nlinarith [norm_nonneg v0, sqrt_nonneg (2 * C)]
  obtain ⟨vmin, hvmin_mem, hvmin_min⟩ :=
    T.exists_min_image (fun v : L => ‖(v : EuclideanSpace ℝ (Fin k))‖ ^ 2) ⟨⟨v0, hv0_mem⟩, hv0_in_T⟩
  have hvmin_ne : (vmin : EuclideanSpace ℝ (Fin k)) ≠ 0 := by
    have := (hfin_ball.mem_toFinset.mp hvmin_mem).1
    intro hz; exact this (Subtype.ext hz)
  have hvmin_le : ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ C := by
    by_contra hgt
    push Not at hgt
    let R := √((C / 2 + ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 / 2) / 2)
    have hR_pos : 0 < R := sqrt_pos.mpr (by linarith)
    have hR_sq : R ^ 2 = (C / 2 + ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 / 2) / 2 :=
      sq_sqrt (by linarith)
    obtain ⟨w, hw_mem, hw_ne, hw_lt⟩ := hstep R hR_pos (by linarith)
    have hw_lt_min : ‖w‖ ^ 2 < ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by linarith
    have hw_in_T : (⟨w, hw_mem⟩ : L) ∈ T := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨fun h => hw_ne (congrArg Subtype.val h), ?_⟩
      have : ‖w‖ ^ 2 < (√(2 * C)) ^ 2 := by
        rw [sq_sqrt (by positivity)]
        have hvmin_sq : ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 < 2 * C := by
          have h1 := (hfin_ball.mem_toFinset.mp hvmin_mem).2
          have := sq_lt_sq' (by linarith [norm_nonneg (vmin : EuclideanSpace ℝ (Fin k)), sqrt_nonneg (2 * C)]) h1
          rwa [sq_sqrt (by positivity)] at this
        linarith
      nlinarith [norm_nonneg w, sqrt_nonneg (2 * C)]
    have hmin := hvmin_min ⟨w, hw_mem⟩ hw_in_T
    linarith
  -- Extract integer coordinates c in basis b
  have hmem_span : (vmin : EuclideanSpace ℝ (Fin k)) ∈ Submodule.span ℤ (Set.range b) :=
    vmin.property
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
  obtain ⟨c, hc⟩ := hmem_span
  refine ⟨c, ?_, ?_⟩
  · intro hcz; apply hvmin_ne; rw [← hc, hcz]; simp
  · have hcoord : (vmin : EuclideanSpace ℝ (Fin k)) = e (B.mulVec (fun j => (c j : ℝ))) := by
      rw [← hc]
      ext i
      simp [b, b_pi, B_lin, e, Matrix.mulVec, dotProduct, Pi.basisFun_apply, Matrix.col_apply,
        zsmul_eq_mul, mul_comm]
    have hnorm : ‖(vmin : EuclideanSpace ℝ (Fin k))‖ ^ 2 =
        ∑ i : Fin k, (B.mulVec (fun j => (c j : ℝ)) i) ^ 2 := by
      rw [hcoord, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [e, Real.norm_eq_abs, sq_abs]
    rw [← hnorm]; exact hvmin_le

end HermiteSVP.Blichfeldt
end Submission_Blichfeldt1914

section Submission_Code

/-! Exact RV64IM image (2837 instrs) and balanced 32-word fetch tree for `dim-1024`. -/
namespace HermiteSVP.Gen

open Riscv RiscvZkvm.Rv64

def image : Riscv.Image := RiscvArtifact.image
def codeLen : Nat := 2837
def defaultLd : Nat := 92

theorem image_data_empty : image.data = [] := rfl

private abbrev c_0 : List Nat := RiscvArtifact.code_0
private theorem c_0_len : c_0.length = 32 := rfl
private abbrev c_1 : List Nat := RiscvArtifact.code_1
private theorem c_1_len : c_1.length = 32 := rfl
private abbrev c_2 : List Nat := RiscvArtifact.code_2
private theorem c_2_len : c_2.length = 32 := rfl
private abbrev c_3 : List Nat := RiscvArtifact.code_3
private theorem c_3_len : c_3.length = 32 := rfl
private abbrev c_4 : List Nat := RiscvArtifact.code_4
private theorem c_4_len : c_4.length = 32 := rfl
private abbrev c_5 : List Nat := RiscvArtifact.code_5
private theorem c_5_len : c_5.length = 32 := rfl
private abbrev c_6 : List Nat := RiscvArtifact.code_6
private theorem c_6_len : c_6.length = 32 := rfl
private abbrev c_7 : List Nat := RiscvArtifact.code_7
private theorem c_7_len : c_7.length = 32 := rfl
private abbrev c_8 : List Nat := RiscvArtifact.code_8
private theorem c_8_len : c_8.length = 32 := rfl
private abbrev c_9 : List Nat := RiscvArtifact.code_9
private theorem c_9_len : c_9.length = 32 := rfl
private abbrev c_10 : List Nat := RiscvArtifact.code_10
private theorem c_10_len : c_10.length = 32 := rfl
private abbrev c_11 : List Nat := RiscvArtifact.code_11
private theorem c_11_len : c_11.length = 32 := rfl
private abbrev c_12 : List Nat := RiscvArtifact.code_12
private theorem c_12_len : c_12.length = 32 := rfl
private abbrev c_13 : List Nat := RiscvArtifact.code_13
private theorem c_13_len : c_13.length = 32 := rfl
private abbrev c_14 : List Nat := RiscvArtifact.code_14
private theorem c_14_len : c_14.length = 32 := rfl
private abbrev c_15 : List Nat := RiscvArtifact.code_15
private theorem c_15_len : c_15.length = 32 := rfl
private abbrev c_16 : List Nat := RiscvArtifact.code_16
private theorem c_16_len : c_16.length = 32 := rfl
private abbrev c_17 : List Nat := RiscvArtifact.code_17
private theorem c_17_len : c_17.length = 32 := rfl
private abbrev c_18 : List Nat := RiscvArtifact.code_18
private theorem c_18_len : c_18.length = 32 := rfl
private abbrev c_19 : List Nat := RiscvArtifact.code_19
private theorem c_19_len : c_19.length = 32 := rfl
private abbrev c_20 : List Nat := RiscvArtifact.code_20
private theorem c_20_len : c_20.length = 32 := rfl
private abbrev c_21 : List Nat := RiscvArtifact.code_21
private theorem c_21_len : c_21.length = 32 := rfl
private abbrev c_22 : List Nat := RiscvArtifact.code_22
private theorem c_22_len : c_22.length = 32 := rfl
private abbrev c_23 : List Nat := RiscvArtifact.code_23
private theorem c_23_len : c_23.length = 32 := rfl
private abbrev c_24 : List Nat := RiscvArtifact.code_24
private theorem c_24_len : c_24.length = 32 := rfl
private abbrev c_25 : List Nat := RiscvArtifact.code_25
private theorem c_25_len : c_25.length = 32 := rfl
private abbrev c_26 : List Nat := RiscvArtifact.code_26
private theorem c_26_len : c_26.length = 32 := rfl
private abbrev c_27 : List Nat := RiscvArtifact.code_27
private theorem c_27_len : c_27.length = 32 := rfl
private abbrev c_28 : List Nat := RiscvArtifact.code_28
private theorem c_28_len : c_28.length = 32 := rfl
private abbrev c_29 : List Nat := RiscvArtifact.code_29
private theorem c_29_len : c_29.length = 32 := rfl
private abbrev c_30 : List Nat := RiscvArtifact.code_30
private theorem c_30_len : c_30.length = 32 := rfl
private abbrev c_31 : List Nat := RiscvArtifact.code_31
private theorem c_31_len : c_31.length = 32 := rfl
private abbrev c_32 : List Nat := RiscvArtifact.code_32
private theorem c_32_len : c_32.length = 32 := rfl
private abbrev c_33 : List Nat := RiscvArtifact.code_33
private theorem c_33_len : c_33.length = 32 := rfl
private abbrev c_34 : List Nat := RiscvArtifact.code_34
private theorem c_34_len : c_34.length = 32 := rfl
private abbrev c_35 : List Nat := RiscvArtifact.code_35
private theorem c_35_len : c_35.length = 32 := rfl
private abbrev c_36 : List Nat := RiscvArtifact.code_36
private theorem c_36_len : c_36.length = 32 := rfl
private abbrev c_37 : List Nat := RiscvArtifact.code_37
private theorem c_37_len : c_37.length = 32 := rfl
private abbrev c_38 : List Nat := RiscvArtifact.code_38
private theorem c_38_len : c_38.length = 32 := rfl
private abbrev c_39 : List Nat := RiscvArtifact.code_39
private theorem c_39_len : c_39.length = 32 := rfl
private abbrev c_40 : List Nat := RiscvArtifact.code_40
private theorem c_40_len : c_40.length = 32 := rfl
private abbrev c_41 : List Nat := RiscvArtifact.code_41
private theorem c_41_len : c_41.length = 32 := rfl
private abbrev c_42 : List Nat := RiscvArtifact.code_42
private theorem c_42_len : c_42.length = 32 := rfl
private abbrev c_43 : List Nat := RiscvArtifact.code_43
private theorem c_43_len : c_43.length = 32 := rfl
private abbrev c_44 : List Nat := RiscvArtifact.code_44
private theorem c_44_len : c_44.length = 32 := rfl
private abbrev c_45 : List Nat := RiscvArtifact.code_45
private theorem c_45_len : c_45.length = 32 := rfl
private abbrev c_46 : List Nat := RiscvArtifact.code_46
private theorem c_46_len : c_46.length = 32 := rfl
private abbrev c_47 : List Nat := RiscvArtifact.code_47
private theorem c_47_len : c_47.length = 32 := rfl
private abbrev c_48 : List Nat := RiscvArtifact.code_48
private theorem c_48_len : c_48.length = 32 := rfl
private abbrev c_49 : List Nat := RiscvArtifact.code_49
private theorem c_49_len : c_49.length = 32 := rfl
private abbrev c_50 : List Nat := RiscvArtifact.code_50
private theorem c_50_len : c_50.length = 32 := rfl
private abbrev c_51 : List Nat := RiscvArtifact.code_51
private theorem c_51_len : c_51.length = 32 := rfl
private abbrev c_52 : List Nat := RiscvArtifact.code_52
private theorem c_52_len : c_52.length = 32 := rfl
private abbrev c_53 : List Nat := RiscvArtifact.code_53
private theorem c_53_len : c_53.length = 32 := rfl
private abbrev c_54 : List Nat := RiscvArtifact.code_54
private theorem c_54_len : c_54.length = 32 := rfl
private abbrev c_55 : List Nat := RiscvArtifact.code_55
private theorem c_55_len : c_55.length = 32 := rfl
private abbrev c_56 : List Nat := RiscvArtifact.code_56
private theorem c_56_len : c_56.length = 32 := rfl
private abbrev c_57 : List Nat := RiscvArtifact.code_57
private theorem c_57_len : c_57.length = 32 := rfl
private abbrev c_58 : List Nat := RiscvArtifact.code_58
private theorem c_58_len : c_58.length = 32 := rfl
private abbrev c_59 : List Nat := RiscvArtifact.code_59
private theorem c_59_len : c_59.length = 32 := rfl
private abbrev c_60 : List Nat := RiscvArtifact.code_60
private theorem c_60_len : c_60.length = 32 := rfl
private abbrev c_61 : List Nat := RiscvArtifact.code_61
private theorem c_61_len : c_61.length = 32 := rfl
private abbrev c_62 : List Nat := RiscvArtifact.code_62
private theorem c_62_len : c_62.length = 32 := rfl
private abbrev c_63 : List Nat := RiscvArtifact.code_63
private theorem c_63_len : c_63.length = 32 := rfl
private abbrev c_64 : List Nat := RiscvArtifact.code_64
private theorem c_64_len : c_64.length = 32 := rfl
private abbrev c_65 : List Nat := RiscvArtifact.code_65
private theorem c_65_len : c_65.length = 32 := rfl
private abbrev c_66 : List Nat := RiscvArtifact.code_66
private theorem c_66_len : c_66.length = 32 := rfl
private abbrev c_67 : List Nat := RiscvArtifact.code_67
private theorem c_67_len : c_67.length = 32 := rfl
private abbrev c_68 : List Nat := RiscvArtifact.code_68
private theorem c_68_len : c_68.length = 32 := rfl
private abbrev c_69 : List Nat := RiscvArtifact.code_69
private theorem c_69_len : c_69.length = 32 := rfl
private abbrev c_70 : List Nat := RiscvArtifact.code_70
private theorem c_70_len : c_70.length = 32 := rfl
private abbrev c_71 : List Nat := RiscvArtifact.code_71
private theorem c_71_len : c_71.length = 32 := rfl
private abbrev c_72 : List Nat := RiscvArtifact.code_72
private theorem c_72_len : c_72.length = 32 := rfl
private abbrev c_73 : List Nat := RiscvArtifact.code_73
private theorem c_73_len : c_73.length = 32 := rfl
private abbrev c_74 : List Nat := RiscvArtifact.code_74
private theorem c_74_len : c_74.length = 32 := rfl
private abbrev c_75 : List Nat := RiscvArtifact.code_75
private theorem c_75_len : c_75.length = 32 := rfl
private abbrev c_76 : List Nat := RiscvArtifact.code_76
private theorem c_76_len : c_76.length = 32 := rfl
private abbrev c_77 : List Nat := RiscvArtifact.code_77
private theorem c_77_len : c_77.length = 32 := rfl
private abbrev c_78 : List Nat := RiscvArtifact.code_78
private theorem c_78_len : c_78.length = 32 := rfl
private abbrev c_79 : List Nat := RiscvArtifact.code_79
private theorem c_79_len : c_79.length = 32 := rfl
private abbrev c_80 : List Nat := RiscvArtifact.code_80
private theorem c_80_len : c_80.length = 32 := rfl
private abbrev c_81 : List Nat := RiscvArtifact.code_81
private theorem c_81_len : c_81.length = 32 := rfl
private abbrev c_82 : List Nat := RiscvArtifact.code_82
private theorem c_82_len : c_82.length = 32 := rfl
private abbrev c_83 : List Nat := RiscvArtifact.code_83
private theorem c_83_len : c_83.length = 32 := rfl
private abbrev c_84 : List Nat := RiscvArtifact.code_84
private theorem c_84_len : c_84.length = 32 := rfl
private abbrev c_85 : List Nat := RiscvArtifact.code_85
private theorem c_85_len : c_85.length = 32 := rfl
private abbrev c_86 : List Nat := RiscvArtifact.code_86
private theorem c_86_len : c_86.length = 32 := rfl
private abbrev c_87 : List Nat := RiscvArtifact.code_87
private theorem c_87_len : c_87.length = 32 := rfl
private abbrev c_88 : List Nat := RiscvArtifact.code_88
private theorem c_88_len : c_88.length = 21 := rfl

private def getChunk : Nat → List Nat
  | 0 => c_0
  | 1 => c_1
  | 2 => c_2
  | 3 => c_3
  | 4 => c_4
  | 5 => c_5
  | 6 => c_6
  | 7 => c_7
  | 8 => c_8
  | 9 => c_9
  | 10 => c_10
  | 11 => c_11
  | 12 => c_12
  | 13 => c_13
  | 14 => c_14
  | 15 => c_15
  | 16 => c_16
  | 17 => c_17
  | 18 => c_18
  | 19 => c_19
  | 20 => c_20
  | 21 => c_21
  | 22 => c_22
  | 23 => c_23
  | 24 => c_24
  | 25 => c_25
  | 26 => c_26
  | 27 => c_27
  | 28 => c_28
  | 29 => c_29
  | 30 => c_30
  | 31 => c_31
  | 32 => c_32
  | 33 => c_33
  | 34 => c_34
  | 35 => c_35
  | 36 => c_36
  | 37 => c_37
  | 38 => c_38
  | 39 => c_39
  | 40 => c_40
  | 41 => c_41
  | 42 => c_42
  | 43 => c_43
  | 44 => c_44
  | 45 => c_45
  | 46 => c_46
  | 47 => c_47
  | 48 => c_48
  | 49 => c_49
  | 50 => c_50
  | 51 => c_51
  | 52 => c_52
  | 53 => c_53
  | 54 => c_54
  | 55 => c_55
  | 56 => c_56
  | 57 => c_57
  | 58 => c_58
  | 59 => c_59
  | 60 => c_60
  | 61 => c_61
  | 62 => c_62
  | 63 => c_63
  | 64 => c_64
  | 65 => c_65
  | 66 => c_66
  | 67 => c_67
  | 68 => c_68
  | 69 => c_69
  | 70 => c_70
  | 71 => c_71
  | 72 => c_72
  | 73 => c_73
  | 74 => c_74
  | 75 => c_75
  | 76 => c_76
  | 77 => c_77
  | 78 => c_78
  | 79 => c_79
  | 80 => c_80
  | 81 => c_81
  | 82 => c_82
  | 83 => c_83
  | 84 => c_84
  | 85 => c_85
  | 86 => c_86
  | 87 => c_87
  | 88 => c_88
  | _ => []

private theorem list_getElem?_append_left {α : Type} (xs ys : List α) (i : Nat) (h : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? := List.getElem?_append_left h
private theorem list_getElem?_append_right {α : Type} (xs ys : List α) (i : Nat) (h : xs.length ≤ i) :
    (xs ++ ys)[i]? = ys[i - xs.length]? := List.getElem?_append_right h

private theorem get_c_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 32) :
    c_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 0 := by omega
  have hm : i - 0 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_1 (i : Nat) (h1 : 32 ≤ i) (h2 : i < 64) :
    c_1[i - 32]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 1 := by omega
  have hm : i - 32 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_2 (i : Nat) (h1 : 64 ≤ i) (h2 : i < 96) :
    c_2[i - 64]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 2 := by omega
  have hm : i - 64 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_3 (i : Nat) (h1 : 96 ≤ i) (h2 : i < 128) :
    c_3[i - 96]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 3 := by omega
  have hm : i - 96 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_4 (i : Nat) (h1 : 128 ≤ i) (h2 : i < 160) :
    c_4[i - 128]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 4 := by omega
  have hm : i - 128 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_5 (i : Nat) (h1 : 160 ≤ i) (h2 : i < 192) :
    c_5[i - 160]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 5 := by omega
  have hm : i - 160 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_6 (i : Nat) (h1 : 192 ≤ i) (h2 : i < 224) :
    c_6[i - 192]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 6 := by omega
  have hm : i - 192 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_7 (i : Nat) (h1 : 224 ≤ i) (h2 : i < 256) :
    c_7[i - 224]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 7 := by omega
  have hm : i - 224 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_8 (i : Nat) (h1 : 256 ≤ i) (h2 : i < 288) :
    c_8[i - 256]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 8 := by omega
  have hm : i - 256 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_9 (i : Nat) (h1 : 288 ≤ i) (h2 : i < 320) :
    c_9[i - 288]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 9 := by omega
  have hm : i - 288 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_10 (i : Nat) (h1 : 320 ≤ i) (h2 : i < 352) :
    c_10[i - 320]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 10 := by omega
  have hm : i - 320 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_11 (i : Nat) (h1 : 352 ≤ i) (h2 : i < 384) :
    c_11[i - 352]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 11 := by omega
  have hm : i - 352 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_12 (i : Nat) (h1 : 384 ≤ i) (h2 : i < 416) :
    c_12[i - 384]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 12 := by omega
  have hm : i - 384 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_13 (i : Nat) (h1 : 416 ≤ i) (h2 : i < 448) :
    c_13[i - 416]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 13 := by omega
  have hm : i - 416 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_14 (i : Nat) (h1 : 448 ≤ i) (h2 : i < 480) :
    c_14[i - 448]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 14 := by omega
  have hm : i - 448 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_15 (i : Nat) (h1 : 480 ≤ i) (h2 : i < 512) :
    c_15[i - 480]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 15 := by omega
  have hm : i - 480 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_16 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 544) :
    c_16[i - 512]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 16 := by omega
  have hm : i - 512 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_17 (i : Nat) (h1 : 544 ≤ i) (h2 : i < 576) :
    c_17[i - 544]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 17 := by omega
  have hm : i - 544 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_18 (i : Nat) (h1 : 576 ≤ i) (h2 : i < 608) :
    c_18[i - 576]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 18 := by omega
  have hm : i - 576 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_19 (i : Nat) (h1 : 608 ≤ i) (h2 : i < 640) :
    c_19[i - 608]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 19 := by omega
  have hm : i - 608 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_20 (i : Nat) (h1 : 640 ≤ i) (h2 : i < 672) :
    c_20[i - 640]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 20 := by omega
  have hm : i - 640 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_21 (i : Nat) (h1 : 672 ≤ i) (h2 : i < 704) :
    c_21[i - 672]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 21 := by omega
  have hm : i - 672 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_22 (i : Nat) (h1 : 704 ≤ i) (h2 : i < 736) :
    c_22[i - 704]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 22 := by omega
  have hm : i - 704 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_23 (i : Nat) (h1 : 736 ≤ i) (h2 : i < 768) :
    c_23[i - 736]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 23 := by omega
  have hm : i - 736 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_24 (i : Nat) (h1 : 768 ≤ i) (h2 : i < 800) :
    c_24[i - 768]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 24 := by omega
  have hm : i - 768 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_25 (i : Nat) (h1 : 800 ≤ i) (h2 : i < 832) :
    c_25[i - 800]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 25 := by omega
  have hm : i - 800 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_26 (i : Nat) (h1 : 832 ≤ i) (h2 : i < 864) :
    c_26[i - 832]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 26 := by omega
  have hm : i - 832 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_27 (i : Nat) (h1 : 864 ≤ i) (h2 : i < 896) :
    c_27[i - 864]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 27 := by omega
  have hm : i - 864 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_28 (i : Nat) (h1 : 896 ≤ i) (h2 : i < 928) :
    c_28[i - 896]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 28 := by omega
  have hm : i - 896 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_29 (i : Nat) (h1 : 928 ≤ i) (h2 : i < 960) :
    c_29[i - 928]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 29 := by omega
  have hm : i - 928 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_30 (i : Nat) (h1 : 960 ≤ i) (h2 : i < 992) :
    c_30[i - 960]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 30 := by omega
  have hm : i - 960 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_31 (i : Nat) (h1 : 992 ≤ i) (h2 : i < 1024) :
    c_31[i - 992]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 31 := by omega
  have hm : i - 992 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_32 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 1056) :
    c_32[i - 1024]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 32 := by omega
  have hm : i - 1024 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_33 (i : Nat) (h1 : 1056 ≤ i) (h2 : i < 1088) :
    c_33[i - 1056]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 33 := by omega
  have hm : i - 1056 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_34 (i : Nat) (h1 : 1088 ≤ i) (h2 : i < 1120) :
    c_34[i - 1088]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 34 := by omega
  have hm : i - 1088 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_35 (i : Nat) (h1 : 1120 ≤ i) (h2 : i < 1152) :
    c_35[i - 1120]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 35 := by omega
  have hm : i - 1120 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_36 (i : Nat) (h1 : 1152 ≤ i) (h2 : i < 1184) :
    c_36[i - 1152]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 36 := by omega
  have hm : i - 1152 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_37 (i : Nat) (h1 : 1184 ≤ i) (h2 : i < 1216) :
    c_37[i - 1184]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 37 := by omega
  have hm : i - 1184 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_38 (i : Nat) (h1 : 1216 ≤ i) (h2 : i < 1248) :
    c_38[i - 1216]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 38 := by omega
  have hm : i - 1216 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_39 (i : Nat) (h1 : 1248 ≤ i) (h2 : i < 1280) :
    c_39[i - 1248]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 39 := by omega
  have hm : i - 1248 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_40 (i : Nat) (h1 : 1280 ≤ i) (h2 : i < 1312) :
    c_40[i - 1280]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 40 := by omega
  have hm : i - 1280 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_41 (i : Nat) (h1 : 1312 ≤ i) (h2 : i < 1344) :
    c_41[i - 1312]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 41 := by omega
  have hm : i - 1312 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_42 (i : Nat) (h1 : 1344 ≤ i) (h2 : i < 1376) :
    c_42[i - 1344]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 42 := by omega
  have hm : i - 1344 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_43 (i : Nat) (h1 : 1376 ≤ i) (h2 : i < 1408) :
    c_43[i - 1376]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 43 := by omega
  have hm : i - 1376 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_44 (i : Nat) (h1 : 1408 ≤ i) (h2 : i < 1440) :
    c_44[i - 1408]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 44 := by omega
  have hm : i - 1408 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_45 (i : Nat) (h1 : 1440 ≤ i) (h2 : i < 1472) :
    c_45[i - 1440]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 45 := by omega
  have hm : i - 1440 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_46 (i : Nat) (h1 : 1472 ≤ i) (h2 : i < 1504) :
    c_46[i - 1472]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 46 := by omega
  have hm : i - 1472 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_47 (i : Nat) (h1 : 1504 ≤ i) (h2 : i < 1536) :
    c_47[i - 1504]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 47 := by omega
  have hm : i - 1504 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_48 (i : Nat) (h1 : 1536 ≤ i) (h2 : i < 1568) :
    c_48[i - 1536]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 48 := by omega
  have hm : i - 1536 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_49 (i : Nat) (h1 : 1568 ≤ i) (h2 : i < 1600) :
    c_49[i - 1568]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 49 := by omega
  have hm : i - 1568 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_50 (i : Nat) (h1 : 1600 ≤ i) (h2 : i < 1632) :
    c_50[i - 1600]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 50 := by omega
  have hm : i - 1600 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_51 (i : Nat) (h1 : 1632 ≤ i) (h2 : i < 1664) :
    c_51[i - 1632]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 51 := by omega
  have hm : i - 1632 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_52 (i : Nat) (h1 : 1664 ≤ i) (h2 : i < 1696) :
    c_52[i - 1664]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 52 := by omega
  have hm : i - 1664 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_53 (i : Nat) (h1 : 1696 ≤ i) (h2 : i < 1728) :
    c_53[i - 1696]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 53 := by omega
  have hm : i - 1696 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_54 (i : Nat) (h1 : 1728 ≤ i) (h2 : i < 1760) :
    c_54[i - 1728]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 54 := by omega
  have hm : i - 1728 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_55 (i : Nat) (h1 : 1760 ≤ i) (h2 : i < 1792) :
    c_55[i - 1760]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 55 := by omega
  have hm : i - 1760 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_56 (i : Nat) (h1 : 1792 ≤ i) (h2 : i < 1824) :
    c_56[i - 1792]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 56 := by omega
  have hm : i - 1792 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_57 (i : Nat) (h1 : 1824 ≤ i) (h2 : i < 1856) :
    c_57[i - 1824]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 57 := by omega
  have hm : i - 1824 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_58 (i : Nat) (h1 : 1856 ≤ i) (h2 : i < 1888) :
    c_58[i - 1856]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 58 := by omega
  have hm : i - 1856 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_59 (i : Nat) (h1 : 1888 ≤ i) (h2 : i < 1920) :
    c_59[i - 1888]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 59 := by omega
  have hm : i - 1888 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_60 (i : Nat) (h1 : 1920 ≤ i) (h2 : i < 1952) :
    c_60[i - 1920]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 60 := by omega
  have hm : i - 1920 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_61 (i : Nat) (h1 : 1952 ≤ i) (h2 : i < 1984) :
    c_61[i - 1952]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 61 := by omega
  have hm : i - 1952 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_62 (i : Nat) (h1 : 1984 ≤ i) (h2 : i < 2016) :
    c_62[i - 1984]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 62 := by omega
  have hm : i - 1984 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_63 (i : Nat) (h1 : 2016 ≤ i) (h2 : i < 2048) :
    c_63[i - 2016]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 63 := by omega
  have hm : i - 2016 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_64 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2080) :
    c_64[i - 2048]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 64 := by omega
  have hm : i - 2048 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_65 (i : Nat) (h1 : 2080 ≤ i) (h2 : i < 2112) :
    c_65[i - 2080]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 65 := by omega
  have hm : i - 2080 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_66 (i : Nat) (h1 : 2112 ≤ i) (h2 : i < 2144) :
    c_66[i - 2112]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 66 := by omega
  have hm : i - 2112 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_67 (i : Nat) (h1 : 2144 ≤ i) (h2 : i < 2176) :
    c_67[i - 2144]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 67 := by omega
  have hm : i - 2144 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_68 (i : Nat) (h1 : 2176 ≤ i) (h2 : i < 2208) :
    c_68[i - 2176]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 68 := by omega
  have hm : i - 2176 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_69 (i : Nat) (h1 : 2208 ≤ i) (h2 : i < 2240) :
    c_69[i - 2208]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 69 := by omega
  have hm : i - 2208 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_70 (i : Nat) (h1 : 2240 ≤ i) (h2 : i < 2272) :
    c_70[i - 2240]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 70 := by omega
  have hm : i - 2240 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_71 (i : Nat) (h1 : 2272 ≤ i) (h2 : i < 2304) :
    c_71[i - 2272]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 71 := by omega
  have hm : i - 2272 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_72 (i : Nat) (h1 : 2304 ≤ i) (h2 : i < 2336) :
    c_72[i - 2304]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 72 := by omega
  have hm : i - 2304 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_73 (i : Nat) (h1 : 2336 ≤ i) (h2 : i < 2368) :
    c_73[i - 2336]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 73 := by omega
  have hm : i - 2336 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_74 (i : Nat) (h1 : 2368 ≤ i) (h2 : i < 2400) :
    c_74[i - 2368]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 74 := by omega
  have hm : i - 2368 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_75 (i : Nat) (h1 : 2400 ≤ i) (h2 : i < 2432) :
    c_75[i - 2400]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 75 := by omega
  have hm : i - 2400 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_76 (i : Nat) (h1 : 2432 ≤ i) (h2 : i < 2464) :
    c_76[i - 2432]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 76 := by omega
  have hm : i - 2432 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_77 (i : Nat) (h1 : 2464 ≤ i) (h2 : i < 2496) :
    c_77[i - 2464]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 77 := by omega
  have hm : i - 2464 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_78 (i : Nat) (h1 : 2496 ≤ i) (h2 : i < 2528) :
    c_78[i - 2496]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 78 := by omega
  have hm : i - 2496 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_79 (i : Nat) (h1 : 2528 ≤ i) (h2 : i < 2560) :
    c_79[i - 2528]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 79 := by omega
  have hm : i - 2528 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_80 (i : Nat) (h1 : 2560 ≤ i) (h2 : i < 2592) :
    c_80[i - 2560]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 80 := by omega
  have hm : i - 2560 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_81 (i : Nat) (h1 : 2592 ≤ i) (h2 : i < 2624) :
    c_81[i - 2592]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 81 := by omega
  have hm : i - 2592 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_82 (i : Nat) (h1 : 2624 ≤ i) (h2 : i < 2656) :
    c_82[i - 2624]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 82 := by omega
  have hm : i - 2624 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_83 (i : Nat) (h1 : 2656 ≤ i) (h2 : i < 2688) :
    c_83[i - 2656]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 83 := by omega
  have hm : i - 2656 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_84 (i : Nat) (h1 : 2688 ≤ i) (h2 : i < 2720) :
    c_84[i - 2688]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 84 := by omega
  have hm : i - 2688 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_85 (i : Nat) (h1 : 2720 ≤ i) (h2 : i < 2752) :
    c_85[i - 2720]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 85 := by omega
  have hm : i - 2720 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_86 (i : Nat) (h1 : 2752 ≤ i) (h2 : i < 2784) :
    c_86[i - 2752]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 86 := by omega
  have hm : i - 2752 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_87 (i : Nat) (h1 : 2784 ≤ i) (h2 : i < 2816) :
    c_87[i - 2784]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 87 := by omega
  have hm : i - 2784 = i % 32 := by omega
  rw [hq, hm]; rfl
private theorem get_c_88 (i : Nat) (h1 : 2816 ≤ i) (h2 : i < 2837) :
    c_88[i - 2816]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 88 := by omega
  have hm : i - 2816 = i % 32 := by omega
  rw [hq, hm]; rfl
private abbrev cj_0_0 : List Nat := RiscvArtifact.code_join_0_0
private theorem cj_0_0_len : cj_0_0.length = 64 := by
  show (c_0 ++ c_1).length = 64; rw [List.length_append, c_0_len, c_1_len]
private theorem get_cj_0_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 64) :
    cj_0_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 32
  · rw [show cj_0_0 = c_0 ++ c_1 from rfl, list_getElem?_append_left _ _ _ (by rw [c_0_len]; omega)]
    exact get_c_0 i h1 hlt
  · rw [show cj_0_0 = c_0 ++ c_1 from rfl, list_getElem?_append_right _ _ _ (by rw [c_0_len]; omega),
        show i - 0 - c_0.length = i - 32 by rw [c_0_len]; omega]
    exact get_c_1 i (by omega) h2
private abbrev cj_0_1 : List Nat := RiscvArtifact.code_join_0_1
private theorem cj_0_1_len : cj_0_1.length = 64 := by
  show (c_2 ++ c_3).length = 64; rw [List.length_append, c_2_len, c_3_len]
private theorem get_cj_0_1 (i : Nat) (h1 : 64 ≤ i) (h2 : i < 128) :
    cj_0_1[i - 64]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 96
  · rw [show cj_0_1 = c_2 ++ c_3 from rfl, list_getElem?_append_left _ _ _ (by rw [c_2_len]; omega)]
    exact get_c_2 i h1 hlt
  · rw [show cj_0_1 = c_2 ++ c_3 from rfl, list_getElem?_append_right _ _ _ (by rw [c_2_len]; omega),
        show i - 64 - c_2.length = i - 96 by rw [c_2_len]; omega]
    exact get_c_3 i (by omega) h2
private abbrev cj_0_2 : List Nat := RiscvArtifact.code_join_0_2
private theorem cj_0_2_len : cj_0_2.length = 64 := by
  show (c_4 ++ c_5).length = 64; rw [List.length_append, c_4_len, c_5_len]
private theorem get_cj_0_2 (i : Nat) (h1 : 128 ≤ i) (h2 : i < 192) :
    cj_0_2[i - 128]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 160
  · rw [show cj_0_2 = c_4 ++ c_5 from rfl, list_getElem?_append_left _ _ _ (by rw [c_4_len]; omega)]
    exact get_c_4 i h1 hlt
  · rw [show cj_0_2 = c_4 ++ c_5 from rfl, list_getElem?_append_right _ _ _ (by rw [c_4_len]; omega),
        show i - 128 - c_4.length = i - 160 by rw [c_4_len]; omega]
    exact get_c_5 i (by omega) h2
private abbrev cj_0_3 : List Nat := RiscvArtifact.code_join_0_3
private theorem cj_0_3_len : cj_0_3.length = 64 := by
  show (c_6 ++ c_7).length = 64; rw [List.length_append, c_6_len, c_7_len]
private theorem get_cj_0_3 (i : Nat) (h1 : 192 ≤ i) (h2 : i < 256) :
    cj_0_3[i - 192]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 224
  · rw [show cj_0_3 = c_6 ++ c_7 from rfl, list_getElem?_append_left _ _ _ (by rw [c_6_len]; omega)]
    exact get_c_6 i h1 hlt
  · rw [show cj_0_3 = c_6 ++ c_7 from rfl, list_getElem?_append_right _ _ _ (by rw [c_6_len]; omega),
        show i - 192 - c_6.length = i - 224 by rw [c_6_len]; omega]
    exact get_c_7 i (by omega) h2
private abbrev cj_0_4 : List Nat := RiscvArtifact.code_join_0_4
private theorem cj_0_4_len : cj_0_4.length = 64 := by
  show (c_8 ++ c_9).length = 64; rw [List.length_append, c_8_len, c_9_len]
private theorem get_cj_0_4 (i : Nat) (h1 : 256 ≤ i) (h2 : i < 320) :
    cj_0_4[i - 256]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 288
  · rw [show cj_0_4 = c_8 ++ c_9 from rfl, list_getElem?_append_left _ _ _ (by rw [c_8_len]; omega)]
    exact get_c_8 i h1 hlt
  · rw [show cj_0_4 = c_8 ++ c_9 from rfl, list_getElem?_append_right _ _ _ (by rw [c_8_len]; omega),
        show i - 256 - c_8.length = i - 288 by rw [c_8_len]; omega]
    exact get_c_9 i (by omega) h2
private abbrev cj_0_5 : List Nat := RiscvArtifact.code_join_0_5
private theorem cj_0_5_len : cj_0_5.length = 64 := by
  show (c_10 ++ c_11).length = 64; rw [List.length_append, c_10_len, c_11_len]
private theorem get_cj_0_5 (i : Nat) (h1 : 320 ≤ i) (h2 : i < 384) :
    cj_0_5[i - 320]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 352
  · rw [show cj_0_5 = c_10 ++ c_11 from rfl, list_getElem?_append_left _ _ _ (by rw [c_10_len]; omega)]
    exact get_c_10 i h1 hlt
  · rw [show cj_0_5 = c_10 ++ c_11 from rfl, list_getElem?_append_right _ _ _ (by rw [c_10_len]; omega),
        show i - 320 - c_10.length = i - 352 by rw [c_10_len]; omega]
    exact get_c_11 i (by omega) h2
private abbrev cj_0_6 : List Nat := RiscvArtifact.code_join_0_6
private theorem cj_0_6_len : cj_0_6.length = 64 := by
  show (c_12 ++ c_13).length = 64; rw [List.length_append, c_12_len, c_13_len]
private theorem get_cj_0_6 (i : Nat) (h1 : 384 ≤ i) (h2 : i < 448) :
    cj_0_6[i - 384]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 416
  · rw [show cj_0_6 = c_12 ++ c_13 from rfl, list_getElem?_append_left _ _ _ (by rw [c_12_len]; omega)]
    exact get_c_12 i h1 hlt
  · rw [show cj_0_6 = c_12 ++ c_13 from rfl, list_getElem?_append_right _ _ _ (by rw [c_12_len]; omega),
        show i - 384 - c_12.length = i - 416 by rw [c_12_len]; omega]
    exact get_c_13 i (by omega) h2
private abbrev cj_0_7 : List Nat := RiscvArtifact.code_join_0_7
private theorem cj_0_7_len : cj_0_7.length = 64 := by
  show (c_14 ++ c_15).length = 64; rw [List.length_append, c_14_len, c_15_len]
private theorem get_cj_0_7 (i : Nat) (h1 : 448 ≤ i) (h2 : i < 512) :
    cj_0_7[i - 448]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 480
  · rw [show cj_0_7 = c_14 ++ c_15 from rfl, list_getElem?_append_left _ _ _ (by rw [c_14_len]; omega)]
    exact get_c_14 i h1 hlt
  · rw [show cj_0_7 = c_14 ++ c_15 from rfl, list_getElem?_append_right _ _ _ (by rw [c_14_len]; omega),
        show i - 448 - c_14.length = i - 480 by rw [c_14_len]; omega]
    exact get_c_15 i (by omega) h2
private abbrev cj_0_8 : List Nat := RiscvArtifact.code_join_0_8
private theorem cj_0_8_len : cj_0_8.length = 64 := by
  show (c_16 ++ c_17).length = 64; rw [List.length_append, c_16_len, c_17_len]
private theorem get_cj_0_8 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 576) :
    cj_0_8[i - 512]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 544
  · rw [show cj_0_8 = c_16 ++ c_17 from rfl, list_getElem?_append_left _ _ _ (by rw [c_16_len]; omega)]
    exact get_c_16 i h1 hlt
  · rw [show cj_0_8 = c_16 ++ c_17 from rfl, list_getElem?_append_right _ _ _ (by rw [c_16_len]; omega),
        show i - 512 - c_16.length = i - 544 by rw [c_16_len]; omega]
    exact get_c_17 i (by omega) h2
private abbrev cj_0_9 : List Nat := RiscvArtifact.code_join_0_9
private theorem cj_0_9_len : cj_0_9.length = 64 := by
  show (c_18 ++ c_19).length = 64; rw [List.length_append, c_18_len, c_19_len]
private theorem get_cj_0_9 (i : Nat) (h1 : 576 ≤ i) (h2 : i < 640) :
    cj_0_9[i - 576]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 608
  · rw [show cj_0_9 = c_18 ++ c_19 from rfl, list_getElem?_append_left _ _ _ (by rw [c_18_len]; omega)]
    exact get_c_18 i h1 hlt
  · rw [show cj_0_9 = c_18 ++ c_19 from rfl, list_getElem?_append_right _ _ _ (by rw [c_18_len]; omega),
        show i - 576 - c_18.length = i - 608 by rw [c_18_len]; omega]
    exact get_c_19 i (by omega) h2
private abbrev cj_0_10 : List Nat := RiscvArtifact.code_join_0_10
private theorem cj_0_10_len : cj_0_10.length = 64 := by
  show (c_20 ++ c_21).length = 64; rw [List.length_append, c_20_len, c_21_len]
private theorem get_cj_0_10 (i : Nat) (h1 : 640 ≤ i) (h2 : i < 704) :
    cj_0_10[i - 640]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 672
  · rw [show cj_0_10 = c_20 ++ c_21 from rfl, list_getElem?_append_left _ _ _ (by rw [c_20_len]; omega)]
    exact get_c_20 i h1 hlt
  · rw [show cj_0_10 = c_20 ++ c_21 from rfl, list_getElem?_append_right _ _ _ (by rw [c_20_len]; omega),
        show i - 640 - c_20.length = i - 672 by rw [c_20_len]; omega]
    exact get_c_21 i (by omega) h2
private abbrev cj_0_11 : List Nat := RiscvArtifact.code_join_0_11
private theorem cj_0_11_len : cj_0_11.length = 64 := by
  show (c_22 ++ c_23).length = 64; rw [List.length_append, c_22_len, c_23_len]
private theorem get_cj_0_11 (i : Nat) (h1 : 704 ≤ i) (h2 : i < 768) :
    cj_0_11[i - 704]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 736
  · rw [show cj_0_11 = c_22 ++ c_23 from rfl, list_getElem?_append_left _ _ _ (by rw [c_22_len]; omega)]
    exact get_c_22 i h1 hlt
  · rw [show cj_0_11 = c_22 ++ c_23 from rfl, list_getElem?_append_right _ _ _ (by rw [c_22_len]; omega),
        show i - 704 - c_22.length = i - 736 by rw [c_22_len]; omega]
    exact get_c_23 i (by omega) h2
private abbrev cj_0_12 : List Nat := RiscvArtifact.code_join_0_12
private theorem cj_0_12_len : cj_0_12.length = 64 := by
  show (c_24 ++ c_25).length = 64; rw [List.length_append, c_24_len, c_25_len]
private theorem get_cj_0_12 (i : Nat) (h1 : 768 ≤ i) (h2 : i < 832) :
    cj_0_12[i - 768]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 800
  · rw [show cj_0_12 = c_24 ++ c_25 from rfl, list_getElem?_append_left _ _ _ (by rw [c_24_len]; omega)]
    exact get_c_24 i h1 hlt
  · rw [show cj_0_12 = c_24 ++ c_25 from rfl, list_getElem?_append_right _ _ _ (by rw [c_24_len]; omega),
        show i - 768 - c_24.length = i - 800 by rw [c_24_len]; omega]
    exact get_c_25 i (by omega) h2
private abbrev cj_0_13 : List Nat := RiscvArtifact.code_join_0_13
private theorem cj_0_13_len : cj_0_13.length = 64 := by
  show (c_26 ++ c_27).length = 64; rw [List.length_append, c_26_len, c_27_len]
private theorem get_cj_0_13 (i : Nat) (h1 : 832 ≤ i) (h2 : i < 896) :
    cj_0_13[i - 832]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 864
  · rw [show cj_0_13 = c_26 ++ c_27 from rfl, list_getElem?_append_left _ _ _ (by rw [c_26_len]; omega)]
    exact get_c_26 i h1 hlt
  · rw [show cj_0_13 = c_26 ++ c_27 from rfl, list_getElem?_append_right _ _ _ (by rw [c_26_len]; omega),
        show i - 832 - c_26.length = i - 864 by rw [c_26_len]; omega]
    exact get_c_27 i (by omega) h2
private abbrev cj_0_14 : List Nat := RiscvArtifact.code_join_0_14
private theorem cj_0_14_len : cj_0_14.length = 64 := by
  show (c_28 ++ c_29).length = 64; rw [List.length_append, c_28_len, c_29_len]
private theorem get_cj_0_14 (i : Nat) (h1 : 896 ≤ i) (h2 : i < 960) :
    cj_0_14[i - 896]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 928
  · rw [show cj_0_14 = c_28 ++ c_29 from rfl, list_getElem?_append_left _ _ _ (by rw [c_28_len]; omega)]
    exact get_c_28 i h1 hlt
  · rw [show cj_0_14 = c_28 ++ c_29 from rfl, list_getElem?_append_right _ _ _ (by rw [c_28_len]; omega),
        show i - 896 - c_28.length = i - 928 by rw [c_28_len]; omega]
    exact get_c_29 i (by omega) h2
private abbrev cj_0_15 : List Nat := RiscvArtifact.code_join_0_15
private theorem cj_0_15_len : cj_0_15.length = 64 := by
  show (c_30 ++ c_31).length = 64; rw [List.length_append, c_30_len, c_31_len]
private theorem get_cj_0_15 (i : Nat) (h1 : 960 ≤ i) (h2 : i < 1024) :
    cj_0_15[i - 960]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 992
  · rw [show cj_0_15 = c_30 ++ c_31 from rfl, list_getElem?_append_left _ _ _ (by rw [c_30_len]; omega)]
    exact get_c_30 i h1 hlt
  · rw [show cj_0_15 = c_30 ++ c_31 from rfl, list_getElem?_append_right _ _ _ (by rw [c_30_len]; omega),
        show i - 960 - c_30.length = i - 992 by rw [c_30_len]; omega]
    exact get_c_31 i (by omega) h2
private abbrev cj_0_16 : List Nat := RiscvArtifact.code_join_0_16
private theorem cj_0_16_len : cj_0_16.length = 64 := by
  show (c_32 ++ c_33).length = 64; rw [List.length_append, c_32_len, c_33_len]
private theorem get_cj_0_16 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 1088) :
    cj_0_16[i - 1024]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1056
  · rw [show cj_0_16 = c_32 ++ c_33 from rfl, list_getElem?_append_left _ _ _ (by rw [c_32_len]; omega)]
    exact get_c_32 i h1 hlt
  · rw [show cj_0_16 = c_32 ++ c_33 from rfl, list_getElem?_append_right _ _ _ (by rw [c_32_len]; omega),
        show i - 1024 - c_32.length = i - 1056 by rw [c_32_len]; omega]
    exact get_c_33 i (by omega) h2
private abbrev cj_0_17 : List Nat := RiscvArtifact.code_join_0_17
private theorem cj_0_17_len : cj_0_17.length = 64 := by
  show (c_34 ++ c_35).length = 64; rw [List.length_append, c_34_len, c_35_len]
private theorem get_cj_0_17 (i : Nat) (h1 : 1088 ≤ i) (h2 : i < 1152) :
    cj_0_17[i - 1088]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1120
  · rw [show cj_0_17 = c_34 ++ c_35 from rfl, list_getElem?_append_left _ _ _ (by rw [c_34_len]; omega)]
    exact get_c_34 i h1 hlt
  · rw [show cj_0_17 = c_34 ++ c_35 from rfl, list_getElem?_append_right _ _ _ (by rw [c_34_len]; omega),
        show i - 1088 - c_34.length = i - 1120 by rw [c_34_len]; omega]
    exact get_c_35 i (by omega) h2
private abbrev cj_0_18 : List Nat := RiscvArtifact.code_join_0_18
private theorem cj_0_18_len : cj_0_18.length = 64 := by
  show (c_36 ++ c_37).length = 64; rw [List.length_append, c_36_len, c_37_len]
private theorem get_cj_0_18 (i : Nat) (h1 : 1152 ≤ i) (h2 : i < 1216) :
    cj_0_18[i - 1152]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1184
  · rw [show cj_0_18 = c_36 ++ c_37 from rfl, list_getElem?_append_left _ _ _ (by rw [c_36_len]; omega)]
    exact get_c_36 i h1 hlt
  · rw [show cj_0_18 = c_36 ++ c_37 from rfl, list_getElem?_append_right _ _ _ (by rw [c_36_len]; omega),
        show i - 1152 - c_36.length = i - 1184 by rw [c_36_len]; omega]
    exact get_c_37 i (by omega) h2
private abbrev cj_0_19 : List Nat := RiscvArtifact.code_join_0_19
private theorem cj_0_19_len : cj_0_19.length = 64 := by
  show (c_38 ++ c_39).length = 64; rw [List.length_append, c_38_len, c_39_len]
private theorem get_cj_0_19 (i : Nat) (h1 : 1216 ≤ i) (h2 : i < 1280) :
    cj_0_19[i - 1216]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1248
  · rw [show cj_0_19 = c_38 ++ c_39 from rfl, list_getElem?_append_left _ _ _ (by rw [c_38_len]; omega)]
    exact get_c_38 i h1 hlt
  · rw [show cj_0_19 = c_38 ++ c_39 from rfl, list_getElem?_append_right _ _ _ (by rw [c_38_len]; omega),
        show i - 1216 - c_38.length = i - 1248 by rw [c_38_len]; omega]
    exact get_c_39 i (by omega) h2
private abbrev cj_0_20 : List Nat := RiscvArtifact.code_join_0_20
private theorem cj_0_20_len : cj_0_20.length = 64 := by
  show (c_40 ++ c_41).length = 64; rw [List.length_append, c_40_len, c_41_len]
private theorem get_cj_0_20 (i : Nat) (h1 : 1280 ≤ i) (h2 : i < 1344) :
    cj_0_20[i - 1280]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1312
  · rw [show cj_0_20 = c_40 ++ c_41 from rfl, list_getElem?_append_left _ _ _ (by rw [c_40_len]; omega)]
    exact get_c_40 i h1 hlt
  · rw [show cj_0_20 = c_40 ++ c_41 from rfl, list_getElem?_append_right _ _ _ (by rw [c_40_len]; omega),
        show i - 1280 - c_40.length = i - 1312 by rw [c_40_len]; omega]
    exact get_c_41 i (by omega) h2
private abbrev cj_0_21 : List Nat := RiscvArtifact.code_join_0_21
private theorem cj_0_21_len : cj_0_21.length = 64 := by
  show (c_42 ++ c_43).length = 64; rw [List.length_append, c_42_len, c_43_len]
private theorem get_cj_0_21 (i : Nat) (h1 : 1344 ≤ i) (h2 : i < 1408) :
    cj_0_21[i - 1344]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1376
  · rw [show cj_0_21 = c_42 ++ c_43 from rfl, list_getElem?_append_left _ _ _ (by rw [c_42_len]; omega)]
    exact get_c_42 i h1 hlt
  · rw [show cj_0_21 = c_42 ++ c_43 from rfl, list_getElem?_append_right _ _ _ (by rw [c_42_len]; omega),
        show i - 1344 - c_42.length = i - 1376 by rw [c_42_len]; omega]
    exact get_c_43 i (by omega) h2
private abbrev cj_0_22 : List Nat := RiscvArtifact.code_join_0_22
private theorem cj_0_22_len : cj_0_22.length = 64 := by
  show (c_44 ++ c_45).length = 64; rw [List.length_append, c_44_len, c_45_len]
private theorem get_cj_0_22 (i : Nat) (h1 : 1408 ≤ i) (h2 : i < 1472) :
    cj_0_22[i - 1408]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1440
  · rw [show cj_0_22 = c_44 ++ c_45 from rfl, list_getElem?_append_left _ _ _ (by rw [c_44_len]; omega)]
    exact get_c_44 i h1 hlt
  · rw [show cj_0_22 = c_44 ++ c_45 from rfl, list_getElem?_append_right _ _ _ (by rw [c_44_len]; omega),
        show i - 1408 - c_44.length = i - 1440 by rw [c_44_len]; omega]
    exact get_c_45 i (by omega) h2
private abbrev cj_0_23 : List Nat := RiscvArtifact.code_join_0_23
private theorem cj_0_23_len : cj_0_23.length = 64 := by
  show (c_46 ++ c_47).length = 64; rw [List.length_append, c_46_len, c_47_len]
private theorem get_cj_0_23 (i : Nat) (h1 : 1472 ≤ i) (h2 : i < 1536) :
    cj_0_23[i - 1472]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1504
  · rw [show cj_0_23 = c_46 ++ c_47 from rfl, list_getElem?_append_left _ _ _ (by rw [c_46_len]; omega)]
    exact get_c_46 i h1 hlt
  · rw [show cj_0_23 = c_46 ++ c_47 from rfl, list_getElem?_append_right _ _ _ (by rw [c_46_len]; omega),
        show i - 1472 - c_46.length = i - 1504 by rw [c_46_len]; omega]
    exact get_c_47 i (by omega) h2
private abbrev cj_0_24 : List Nat := RiscvArtifact.code_join_0_24
private theorem cj_0_24_len : cj_0_24.length = 64 := by
  show (c_48 ++ c_49).length = 64; rw [List.length_append, c_48_len, c_49_len]
private theorem get_cj_0_24 (i : Nat) (h1 : 1536 ≤ i) (h2 : i < 1600) :
    cj_0_24[i - 1536]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1568
  · rw [show cj_0_24 = c_48 ++ c_49 from rfl, list_getElem?_append_left _ _ _ (by rw [c_48_len]; omega)]
    exact get_c_48 i h1 hlt
  · rw [show cj_0_24 = c_48 ++ c_49 from rfl, list_getElem?_append_right _ _ _ (by rw [c_48_len]; omega),
        show i - 1536 - c_48.length = i - 1568 by rw [c_48_len]; omega]
    exact get_c_49 i (by omega) h2
private abbrev cj_0_25 : List Nat := RiscvArtifact.code_join_0_25
private theorem cj_0_25_len : cj_0_25.length = 64 := by
  show (c_50 ++ c_51).length = 64; rw [List.length_append, c_50_len, c_51_len]
private theorem get_cj_0_25 (i : Nat) (h1 : 1600 ≤ i) (h2 : i < 1664) :
    cj_0_25[i - 1600]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1632
  · rw [show cj_0_25 = c_50 ++ c_51 from rfl, list_getElem?_append_left _ _ _ (by rw [c_50_len]; omega)]
    exact get_c_50 i h1 hlt
  · rw [show cj_0_25 = c_50 ++ c_51 from rfl, list_getElem?_append_right _ _ _ (by rw [c_50_len]; omega),
        show i - 1600 - c_50.length = i - 1632 by rw [c_50_len]; omega]
    exact get_c_51 i (by omega) h2
private abbrev cj_0_26 : List Nat := RiscvArtifact.code_join_0_26
private theorem cj_0_26_len : cj_0_26.length = 64 := by
  show (c_52 ++ c_53).length = 64; rw [List.length_append, c_52_len, c_53_len]
private theorem get_cj_0_26 (i : Nat) (h1 : 1664 ≤ i) (h2 : i < 1728) :
    cj_0_26[i - 1664]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1696
  · rw [show cj_0_26 = c_52 ++ c_53 from rfl, list_getElem?_append_left _ _ _ (by rw [c_52_len]; omega)]
    exact get_c_52 i h1 hlt
  · rw [show cj_0_26 = c_52 ++ c_53 from rfl, list_getElem?_append_right _ _ _ (by rw [c_52_len]; omega),
        show i - 1664 - c_52.length = i - 1696 by rw [c_52_len]; omega]
    exact get_c_53 i (by omega) h2
private abbrev cj_0_27 : List Nat := RiscvArtifact.code_join_0_27
private theorem cj_0_27_len : cj_0_27.length = 64 := by
  show (c_54 ++ c_55).length = 64; rw [List.length_append, c_54_len, c_55_len]
private theorem get_cj_0_27 (i : Nat) (h1 : 1728 ≤ i) (h2 : i < 1792) :
    cj_0_27[i - 1728]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1760
  · rw [show cj_0_27 = c_54 ++ c_55 from rfl, list_getElem?_append_left _ _ _ (by rw [c_54_len]; omega)]
    exact get_c_54 i h1 hlt
  · rw [show cj_0_27 = c_54 ++ c_55 from rfl, list_getElem?_append_right _ _ _ (by rw [c_54_len]; omega),
        show i - 1728 - c_54.length = i - 1760 by rw [c_54_len]; omega]
    exact get_c_55 i (by omega) h2
private abbrev cj_0_28 : List Nat := RiscvArtifact.code_join_0_28
private theorem cj_0_28_len : cj_0_28.length = 64 := by
  show (c_56 ++ c_57).length = 64; rw [List.length_append, c_56_len, c_57_len]
private theorem get_cj_0_28 (i : Nat) (h1 : 1792 ≤ i) (h2 : i < 1856) :
    cj_0_28[i - 1792]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1824
  · rw [show cj_0_28 = c_56 ++ c_57 from rfl, list_getElem?_append_left _ _ _ (by rw [c_56_len]; omega)]
    exact get_c_56 i h1 hlt
  · rw [show cj_0_28 = c_56 ++ c_57 from rfl, list_getElem?_append_right _ _ _ (by rw [c_56_len]; omega),
        show i - 1792 - c_56.length = i - 1824 by rw [c_56_len]; omega]
    exact get_c_57 i (by omega) h2
private abbrev cj_0_29 : List Nat := RiscvArtifact.code_join_0_29
private theorem cj_0_29_len : cj_0_29.length = 64 := by
  show (c_58 ++ c_59).length = 64; rw [List.length_append, c_58_len, c_59_len]
private theorem get_cj_0_29 (i : Nat) (h1 : 1856 ≤ i) (h2 : i < 1920) :
    cj_0_29[i - 1856]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1888
  · rw [show cj_0_29 = c_58 ++ c_59 from rfl, list_getElem?_append_left _ _ _ (by rw [c_58_len]; omega)]
    exact get_c_58 i h1 hlt
  · rw [show cj_0_29 = c_58 ++ c_59 from rfl, list_getElem?_append_right _ _ _ (by rw [c_58_len]; omega),
        show i - 1856 - c_58.length = i - 1888 by rw [c_58_len]; omega]
    exact get_c_59 i (by omega) h2
private abbrev cj_0_30 : List Nat := RiscvArtifact.code_join_0_30
private theorem cj_0_30_len : cj_0_30.length = 64 := by
  show (c_60 ++ c_61).length = 64; rw [List.length_append, c_60_len, c_61_len]
private theorem get_cj_0_30 (i : Nat) (h1 : 1920 ≤ i) (h2 : i < 1984) :
    cj_0_30[i - 1920]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1952
  · rw [show cj_0_30 = c_60 ++ c_61 from rfl, list_getElem?_append_left _ _ _ (by rw [c_60_len]; omega)]
    exact get_c_60 i h1 hlt
  · rw [show cj_0_30 = c_60 ++ c_61 from rfl, list_getElem?_append_right _ _ _ (by rw [c_60_len]; omega),
        show i - 1920 - c_60.length = i - 1952 by rw [c_60_len]; omega]
    exact get_c_61 i (by omega) h2
private abbrev cj_0_31 : List Nat := RiscvArtifact.code_join_0_31
private theorem cj_0_31_len : cj_0_31.length = 64 := by
  show (c_62 ++ c_63).length = 64; rw [List.length_append, c_62_len, c_63_len]
private theorem get_cj_0_31 (i : Nat) (h1 : 1984 ≤ i) (h2 : i < 2048) :
    cj_0_31[i - 1984]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2016
  · rw [show cj_0_31 = c_62 ++ c_63 from rfl, list_getElem?_append_left _ _ _ (by rw [c_62_len]; omega)]
    exact get_c_62 i h1 hlt
  · rw [show cj_0_31 = c_62 ++ c_63 from rfl, list_getElem?_append_right _ _ _ (by rw [c_62_len]; omega),
        show i - 1984 - c_62.length = i - 2016 by rw [c_62_len]; omega]
    exact get_c_63 i (by omega) h2
private abbrev cj_0_32 : List Nat := RiscvArtifact.code_join_0_32
private theorem cj_0_32_len : cj_0_32.length = 64 := by
  show (c_64 ++ c_65).length = 64; rw [List.length_append, c_64_len, c_65_len]
private theorem get_cj_0_32 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2112) :
    cj_0_32[i - 2048]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2080
  · rw [show cj_0_32 = c_64 ++ c_65 from rfl, list_getElem?_append_left _ _ _ (by rw [c_64_len]; omega)]
    exact get_c_64 i h1 hlt
  · rw [show cj_0_32 = c_64 ++ c_65 from rfl, list_getElem?_append_right _ _ _ (by rw [c_64_len]; omega),
        show i - 2048 - c_64.length = i - 2080 by rw [c_64_len]; omega]
    exact get_c_65 i (by omega) h2
private abbrev cj_0_33 : List Nat := RiscvArtifact.code_join_0_33
private theorem cj_0_33_len : cj_0_33.length = 64 := by
  show (c_66 ++ c_67).length = 64; rw [List.length_append, c_66_len, c_67_len]
private theorem get_cj_0_33 (i : Nat) (h1 : 2112 ≤ i) (h2 : i < 2176) :
    cj_0_33[i - 2112]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2144
  · rw [show cj_0_33 = c_66 ++ c_67 from rfl, list_getElem?_append_left _ _ _ (by rw [c_66_len]; omega)]
    exact get_c_66 i h1 hlt
  · rw [show cj_0_33 = c_66 ++ c_67 from rfl, list_getElem?_append_right _ _ _ (by rw [c_66_len]; omega),
        show i - 2112 - c_66.length = i - 2144 by rw [c_66_len]; omega]
    exact get_c_67 i (by omega) h2
private abbrev cj_0_34 : List Nat := RiscvArtifact.code_join_0_34
private theorem cj_0_34_len : cj_0_34.length = 64 := by
  show (c_68 ++ c_69).length = 64; rw [List.length_append, c_68_len, c_69_len]
private theorem get_cj_0_34 (i : Nat) (h1 : 2176 ≤ i) (h2 : i < 2240) :
    cj_0_34[i - 2176]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2208
  · rw [show cj_0_34 = c_68 ++ c_69 from rfl, list_getElem?_append_left _ _ _ (by rw [c_68_len]; omega)]
    exact get_c_68 i h1 hlt
  · rw [show cj_0_34 = c_68 ++ c_69 from rfl, list_getElem?_append_right _ _ _ (by rw [c_68_len]; omega),
        show i - 2176 - c_68.length = i - 2208 by rw [c_68_len]; omega]
    exact get_c_69 i (by omega) h2
private abbrev cj_0_35 : List Nat := RiscvArtifact.code_join_0_35
private theorem cj_0_35_len : cj_0_35.length = 64 := by
  show (c_70 ++ c_71).length = 64; rw [List.length_append, c_70_len, c_71_len]
private theorem get_cj_0_35 (i : Nat) (h1 : 2240 ≤ i) (h2 : i < 2304) :
    cj_0_35[i - 2240]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2272
  · rw [show cj_0_35 = c_70 ++ c_71 from rfl, list_getElem?_append_left _ _ _ (by rw [c_70_len]; omega)]
    exact get_c_70 i h1 hlt
  · rw [show cj_0_35 = c_70 ++ c_71 from rfl, list_getElem?_append_right _ _ _ (by rw [c_70_len]; omega),
        show i - 2240 - c_70.length = i - 2272 by rw [c_70_len]; omega]
    exact get_c_71 i (by omega) h2
private abbrev cj_0_36 : List Nat := RiscvArtifact.code_join_0_36
private theorem cj_0_36_len : cj_0_36.length = 64 := by
  show (c_72 ++ c_73).length = 64; rw [List.length_append, c_72_len, c_73_len]
private theorem get_cj_0_36 (i : Nat) (h1 : 2304 ≤ i) (h2 : i < 2368) :
    cj_0_36[i - 2304]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2336
  · rw [show cj_0_36 = c_72 ++ c_73 from rfl, list_getElem?_append_left _ _ _ (by rw [c_72_len]; omega)]
    exact get_c_72 i h1 hlt
  · rw [show cj_0_36 = c_72 ++ c_73 from rfl, list_getElem?_append_right _ _ _ (by rw [c_72_len]; omega),
        show i - 2304 - c_72.length = i - 2336 by rw [c_72_len]; omega]
    exact get_c_73 i (by omega) h2
private abbrev cj_0_37 : List Nat := RiscvArtifact.code_join_0_37
private theorem cj_0_37_len : cj_0_37.length = 64 := by
  show (c_74 ++ c_75).length = 64; rw [List.length_append, c_74_len, c_75_len]
private theorem get_cj_0_37 (i : Nat) (h1 : 2368 ≤ i) (h2 : i < 2432) :
    cj_0_37[i - 2368]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2400
  · rw [show cj_0_37 = c_74 ++ c_75 from rfl, list_getElem?_append_left _ _ _ (by rw [c_74_len]; omega)]
    exact get_c_74 i h1 hlt
  · rw [show cj_0_37 = c_74 ++ c_75 from rfl, list_getElem?_append_right _ _ _ (by rw [c_74_len]; omega),
        show i - 2368 - c_74.length = i - 2400 by rw [c_74_len]; omega]
    exact get_c_75 i (by omega) h2
private abbrev cj_0_38 : List Nat := RiscvArtifact.code_join_0_38
private theorem cj_0_38_len : cj_0_38.length = 64 := by
  show (c_76 ++ c_77).length = 64; rw [List.length_append, c_76_len, c_77_len]
private theorem get_cj_0_38 (i : Nat) (h1 : 2432 ≤ i) (h2 : i < 2496) :
    cj_0_38[i - 2432]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2464
  · rw [show cj_0_38 = c_76 ++ c_77 from rfl, list_getElem?_append_left _ _ _ (by rw [c_76_len]; omega)]
    exact get_c_76 i h1 hlt
  · rw [show cj_0_38 = c_76 ++ c_77 from rfl, list_getElem?_append_right _ _ _ (by rw [c_76_len]; omega),
        show i - 2432 - c_76.length = i - 2464 by rw [c_76_len]; omega]
    exact get_c_77 i (by omega) h2
private abbrev cj_0_39 : List Nat := RiscvArtifact.code_join_0_39
private theorem cj_0_39_len : cj_0_39.length = 64 := by
  show (c_78 ++ c_79).length = 64; rw [List.length_append, c_78_len, c_79_len]
private theorem get_cj_0_39 (i : Nat) (h1 : 2496 ≤ i) (h2 : i < 2560) :
    cj_0_39[i - 2496]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2528
  · rw [show cj_0_39 = c_78 ++ c_79 from rfl, list_getElem?_append_left _ _ _ (by rw [c_78_len]; omega)]
    exact get_c_78 i h1 hlt
  · rw [show cj_0_39 = c_78 ++ c_79 from rfl, list_getElem?_append_right _ _ _ (by rw [c_78_len]; omega),
        show i - 2496 - c_78.length = i - 2528 by rw [c_78_len]; omega]
    exact get_c_79 i (by omega) h2
private abbrev cj_0_40 : List Nat := RiscvArtifact.code_join_0_40
private theorem cj_0_40_len : cj_0_40.length = 64 := by
  show (c_80 ++ c_81).length = 64; rw [List.length_append, c_80_len, c_81_len]
private theorem get_cj_0_40 (i : Nat) (h1 : 2560 ≤ i) (h2 : i < 2624) :
    cj_0_40[i - 2560]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2592
  · rw [show cj_0_40 = c_80 ++ c_81 from rfl, list_getElem?_append_left _ _ _ (by rw [c_80_len]; omega)]
    exact get_c_80 i h1 hlt
  · rw [show cj_0_40 = c_80 ++ c_81 from rfl, list_getElem?_append_right _ _ _ (by rw [c_80_len]; omega),
        show i - 2560 - c_80.length = i - 2592 by rw [c_80_len]; omega]
    exact get_c_81 i (by omega) h2
private abbrev cj_0_41 : List Nat := RiscvArtifact.code_join_0_41
private theorem cj_0_41_len : cj_0_41.length = 64 := by
  show (c_82 ++ c_83).length = 64; rw [List.length_append, c_82_len, c_83_len]
private theorem get_cj_0_41 (i : Nat) (h1 : 2624 ≤ i) (h2 : i < 2688) :
    cj_0_41[i - 2624]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2656
  · rw [show cj_0_41 = c_82 ++ c_83 from rfl, list_getElem?_append_left _ _ _ (by rw [c_82_len]; omega)]
    exact get_c_82 i h1 hlt
  · rw [show cj_0_41 = c_82 ++ c_83 from rfl, list_getElem?_append_right _ _ _ (by rw [c_82_len]; omega),
        show i - 2624 - c_82.length = i - 2656 by rw [c_82_len]; omega]
    exact get_c_83 i (by omega) h2
private abbrev cj_0_42 : List Nat := RiscvArtifact.code_join_0_42
private theorem cj_0_42_len : cj_0_42.length = 64 := by
  show (c_84 ++ c_85).length = 64; rw [List.length_append, c_84_len, c_85_len]
private theorem get_cj_0_42 (i : Nat) (h1 : 2688 ≤ i) (h2 : i < 2752) :
    cj_0_42[i - 2688]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2720
  · rw [show cj_0_42 = c_84 ++ c_85 from rfl, list_getElem?_append_left _ _ _ (by rw [c_84_len]; omega)]
    exact get_c_84 i h1 hlt
  · rw [show cj_0_42 = c_84 ++ c_85 from rfl, list_getElem?_append_right _ _ _ (by rw [c_84_len]; omega),
        show i - 2688 - c_84.length = i - 2720 by rw [c_84_len]; omega]
    exact get_c_85 i (by omega) h2
private abbrev cj_0_43 : List Nat := RiscvArtifact.code_join_0_43
private theorem cj_0_43_len : cj_0_43.length = 64 := by
  show (c_86 ++ c_87).length = 64; rw [List.length_append, c_86_len, c_87_len]
private theorem get_cj_0_43 (i : Nat) (h1 : 2752 ≤ i) (h2 : i < 2816) :
    cj_0_43[i - 2752]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2784
  · rw [show cj_0_43 = c_86 ++ c_87 from rfl, list_getElem?_append_left _ _ _ (by rw [c_86_len]; omega)]
    exact get_c_86 i h1 hlt
  · rw [show cj_0_43 = c_86 ++ c_87 from rfl, list_getElem?_append_right _ _ _ (by rw [c_86_len]; omega),
        show i - 2752 - c_86.length = i - 2784 by rw [c_86_len]; omega]
    exact get_c_87 i (by omega) h2
private abbrev cj_1_0 : List Nat := RiscvArtifact.code_join_1_0
private theorem cj_1_0_len : cj_1_0.length = 128 := by
  show (cj_0_0 ++ cj_0_1).length = 128; rw [List.length_append, cj_0_0_len, cj_0_1_len]
private theorem get_cj_1_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 128) :
    cj_1_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 64
  · rw [show cj_1_0 = cj_0_0 ++ cj_0_1 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_0_len]; omega)]
    exact get_cj_0_0 i h1 hlt
  · rw [show cj_1_0 = cj_0_0 ++ cj_0_1 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_0_len]; omega),
        show i - 0 - cj_0_0.length = i - 64 by rw [cj_0_0_len]; omega]
    exact get_cj_0_1 i (by omega) h2
private abbrev cj_1_1 : List Nat := RiscvArtifact.code_join_1_1
private theorem cj_1_1_len : cj_1_1.length = 128 := by
  show (cj_0_2 ++ cj_0_3).length = 128; rw [List.length_append, cj_0_2_len, cj_0_3_len]
private theorem get_cj_1_1 (i : Nat) (h1 : 128 ≤ i) (h2 : i < 256) :
    cj_1_1[i - 128]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 192
  · rw [show cj_1_1 = cj_0_2 ++ cj_0_3 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_2_len]; omega)]
    exact get_cj_0_2 i h1 hlt
  · rw [show cj_1_1 = cj_0_2 ++ cj_0_3 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_2_len]; omega),
        show i - 128 - cj_0_2.length = i - 192 by rw [cj_0_2_len]; omega]
    exact get_cj_0_3 i (by omega) h2
private abbrev cj_1_2 : List Nat := RiscvArtifact.code_join_1_2
private theorem cj_1_2_len : cj_1_2.length = 128 := by
  show (cj_0_4 ++ cj_0_5).length = 128; rw [List.length_append, cj_0_4_len, cj_0_5_len]
private theorem get_cj_1_2 (i : Nat) (h1 : 256 ≤ i) (h2 : i < 384) :
    cj_1_2[i - 256]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 320
  · rw [show cj_1_2 = cj_0_4 ++ cj_0_5 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_4_len]; omega)]
    exact get_cj_0_4 i h1 hlt
  · rw [show cj_1_2 = cj_0_4 ++ cj_0_5 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_4_len]; omega),
        show i - 256 - cj_0_4.length = i - 320 by rw [cj_0_4_len]; omega]
    exact get_cj_0_5 i (by omega) h2
private abbrev cj_1_3 : List Nat := RiscvArtifact.code_join_1_3
private theorem cj_1_3_len : cj_1_3.length = 128 := by
  show (cj_0_6 ++ cj_0_7).length = 128; rw [List.length_append, cj_0_6_len, cj_0_7_len]
private theorem get_cj_1_3 (i : Nat) (h1 : 384 ≤ i) (h2 : i < 512) :
    cj_1_3[i - 384]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 448
  · rw [show cj_1_3 = cj_0_6 ++ cj_0_7 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_6_len]; omega)]
    exact get_cj_0_6 i h1 hlt
  · rw [show cj_1_3 = cj_0_6 ++ cj_0_7 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_6_len]; omega),
        show i - 384 - cj_0_6.length = i - 448 by rw [cj_0_6_len]; omega]
    exact get_cj_0_7 i (by omega) h2
private abbrev cj_1_4 : List Nat := RiscvArtifact.code_join_1_4
private theorem cj_1_4_len : cj_1_4.length = 128 := by
  show (cj_0_8 ++ cj_0_9).length = 128; rw [List.length_append, cj_0_8_len, cj_0_9_len]
private theorem get_cj_1_4 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 640) :
    cj_1_4[i - 512]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 576
  · rw [show cj_1_4 = cj_0_8 ++ cj_0_9 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_8_len]; omega)]
    exact get_cj_0_8 i h1 hlt
  · rw [show cj_1_4 = cj_0_8 ++ cj_0_9 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_8_len]; omega),
        show i - 512 - cj_0_8.length = i - 576 by rw [cj_0_8_len]; omega]
    exact get_cj_0_9 i (by omega) h2
private abbrev cj_1_5 : List Nat := RiscvArtifact.code_join_1_5
private theorem cj_1_5_len : cj_1_5.length = 128 := by
  show (cj_0_10 ++ cj_0_11).length = 128; rw [List.length_append, cj_0_10_len, cj_0_11_len]
private theorem get_cj_1_5 (i : Nat) (h1 : 640 ≤ i) (h2 : i < 768) :
    cj_1_5[i - 640]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 704
  · rw [show cj_1_5 = cj_0_10 ++ cj_0_11 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_10_len]; omega)]
    exact get_cj_0_10 i h1 hlt
  · rw [show cj_1_5 = cj_0_10 ++ cj_0_11 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_10_len]; omega),
        show i - 640 - cj_0_10.length = i - 704 by rw [cj_0_10_len]; omega]
    exact get_cj_0_11 i (by omega) h2
private abbrev cj_1_6 : List Nat := RiscvArtifact.code_join_1_6
private theorem cj_1_6_len : cj_1_6.length = 128 := by
  show (cj_0_12 ++ cj_0_13).length = 128; rw [List.length_append, cj_0_12_len, cj_0_13_len]
private theorem get_cj_1_6 (i : Nat) (h1 : 768 ≤ i) (h2 : i < 896) :
    cj_1_6[i - 768]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 832
  · rw [show cj_1_6 = cj_0_12 ++ cj_0_13 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_12_len]; omega)]
    exact get_cj_0_12 i h1 hlt
  · rw [show cj_1_6 = cj_0_12 ++ cj_0_13 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_12_len]; omega),
        show i - 768 - cj_0_12.length = i - 832 by rw [cj_0_12_len]; omega]
    exact get_cj_0_13 i (by omega) h2
private abbrev cj_1_7 : List Nat := RiscvArtifact.code_join_1_7
private theorem cj_1_7_len : cj_1_7.length = 128 := by
  show (cj_0_14 ++ cj_0_15).length = 128; rw [List.length_append, cj_0_14_len, cj_0_15_len]
private theorem get_cj_1_7 (i : Nat) (h1 : 896 ≤ i) (h2 : i < 1024) :
    cj_1_7[i - 896]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 960
  · rw [show cj_1_7 = cj_0_14 ++ cj_0_15 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_14_len]; omega)]
    exact get_cj_0_14 i h1 hlt
  · rw [show cj_1_7 = cj_0_14 ++ cj_0_15 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_14_len]; omega),
        show i - 896 - cj_0_14.length = i - 960 by rw [cj_0_14_len]; omega]
    exact get_cj_0_15 i (by omega) h2
private abbrev cj_1_8 : List Nat := RiscvArtifact.code_join_1_8
private theorem cj_1_8_len : cj_1_8.length = 128 := by
  show (cj_0_16 ++ cj_0_17).length = 128; rw [List.length_append, cj_0_16_len, cj_0_17_len]
private theorem get_cj_1_8 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 1152) :
    cj_1_8[i - 1024]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1088
  · rw [show cj_1_8 = cj_0_16 ++ cj_0_17 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_16_len]; omega)]
    exact get_cj_0_16 i h1 hlt
  · rw [show cj_1_8 = cj_0_16 ++ cj_0_17 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_16_len]; omega),
        show i - 1024 - cj_0_16.length = i - 1088 by rw [cj_0_16_len]; omega]
    exact get_cj_0_17 i (by omega) h2
private abbrev cj_1_9 : List Nat := RiscvArtifact.code_join_1_9
private theorem cj_1_9_len : cj_1_9.length = 128 := by
  show (cj_0_18 ++ cj_0_19).length = 128; rw [List.length_append, cj_0_18_len, cj_0_19_len]
private theorem get_cj_1_9 (i : Nat) (h1 : 1152 ≤ i) (h2 : i < 1280) :
    cj_1_9[i - 1152]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1216
  · rw [show cj_1_9 = cj_0_18 ++ cj_0_19 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_18_len]; omega)]
    exact get_cj_0_18 i h1 hlt
  · rw [show cj_1_9 = cj_0_18 ++ cj_0_19 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_18_len]; omega),
        show i - 1152 - cj_0_18.length = i - 1216 by rw [cj_0_18_len]; omega]
    exact get_cj_0_19 i (by omega) h2
private abbrev cj_1_10 : List Nat := RiscvArtifact.code_join_1_10
private theorem cj_1_10_len : cj_1_10.length = 128 := by
  show (cj_0_20 ++ cj_0_21).length = 128; rw [List.length_append, cj_0_20_len, cj_0_21_len]
private theorem get_cj_1_10 (i : Nat) (h1 : 1280 ≤ i) (h2 : i < 1408) :
    cj_1_10[i - 1280]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1344
  · rw [show cj_1_10 = cj_0_20 ++ cj_0_21 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_20_len]; omega)]
    exact get_cj_0_20 i h1 hlt
  · rw [show cj_1_10 = cj_0_20 ++ cj_0_21 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_20_len]; omega),
        show i - 1280 - cj_0_20.length = i - 1344 by rw [cj_0_20_len]; omega]
    exact get_cj_0_21 i (by omega) h2
private abbrev cj_1_11 : List Nat := RiscvArtifact.code_join_1_11
private theorem cj_1_11_len : cj_1_11.length = 128 := by
  show (cj_0_22 ++ cj_0_23).length = 128; rw [List.length_append, cj_0_22_len, cj_0_23_len]
private theorem get_cj_1_11 (i : Nat) (h1 : 1408 ≤ i) (h2 : i < 1536) :
    cj_1_11[i - 1408]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1472
  · rw [show cj_1_11 = cj_0_22 ++ cj_0_23 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_22_len]; omega)]
    exact get_cj_0_22 i h1 hlt
  · rw [show cj_1_11 = cj_0_22 ++ cj_0_23 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_22_len]; omega),
        show i - 1408 - cj_0_22.length = i - 1472 by rw [cj_0_22_len]; omega]
    exact get_cj_0_23 i (by omega) h2
private abbrev cj_1_12 : List Nat := RiscvArtifact.code_join_1_12
private theorem cj_1_12_len : cj_1_12.length = 128 := by
  show (cj_0_24 ++ cj_0_25).length = 128; rw [List.length_append, cj_0_24_len, cj_0_25_len]
private theorem get_cj_1_12 (i : Nat) (h1 : 1536 ≤ i) (h2 : i < 1664) :
    cj_1_12[i - 1536]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1600
  · rw [show cj_1_12 = cj_0_24 ++ cj_0_25 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_24_len]; omega)]
    exact get_cj_0_24 i h1 hlt
  · rw [show cj_1_12 = cj_0_24 ++ cj_0_25 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_24_len]; omega),
        show i - 1536 - cj_0_24.length = i - 1600 by rw [cj_0_24_len]; omega]
    exact get_cj_0_25 i (by omega) h2
private abbrev cj_1_13 : List Nat := RiscvArtifact.code_join_1_13
private theorem cj_1_13_len : cj_1_13.length = 128 := by
  show (cj_0_26 ++ cj_0_27).length = 128; rw [List.length_append, cj_0_26_len, cj_0_27_len]
private theorem get_cj_1_13 (i : Nat) (h1 : 1664 ≤ i) (h2 : i < 1792) :
    cj_1_13[i - 1664]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1728
  · rw [show cj_1_13 = cj_0_26 ++ cj_0_27 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_26_len]; omega)]
    exact get_cj_0_26 i h1 hlt
  · rw [show cj_1_13 = cj_0_26 ++ cj_0_27 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_26_len]; omega),
        show i - 1664 - cj_0_26.length = i - 1728 by rw [cj_0_26_len]; omega]
    exact get_cj_0_27 i (by omega) h2
private abbrev cj_1_14 : List Nat := RiscvArtifact.code_join_1_14
private theorem cj_1_14_len : cj_1_14.length = 128 := by
  show (cj_0_28 ++ cj_0_29).length = 128; rw [List.length_append, cj_0_28_len, cj_0_29_len]
private theorem get_cj_1_14 (i : Nat) (h1 : 1792 ≤ i) (h2 : i < 1920) :
    cj_1_14[i - 1792]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1856
  · rw [show cj_1_14 = cj_0_28 ++ cj_0_29 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_28_len]; omega)]
    exact get_cj_0_28 i h1 hlt
  · rw [show cj_1_14 = cj_0_28 ++ cj_0_29 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_28_len]; omega),
        show i - 1792 - cj_0_28.length = i - 1856 by rw [cj_0_28_len]; omega]
    exact get_cj_0_29 i (by omega) h2
private abbrev cj_1_15 : List Nat := RiscvArtifact.code_join_1_15
private theorem cj_1_15_len : cj_1_15.length = 128 := by
  show (cj_0_30 ++ cj_0_31).length = 128; rw [List.length_append, cj_0_30_len, cj_0_31_len]
private theorem get_cj_1_15 (i : Nat) (h1 : 1920 ≤ i) (h2 : i < 2048) :
    cj_1_15[i - 1920]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1984
  · rw [show cj_1_15 = cj_0_30 ++ cj_0_31 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_30_len]; omega)]
    exact get_cj_0_30 i h1 hlt
  · rw [show cj_1_15 = cj_0_30 ++ cj_0_31 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_30_len]; omega),
        show i - 1920 - cj_0_30.length = i - 1984 by rw [cj_0_30_len]; omega]
    exact get_cj_0_31 i (by omega) h2
private abbrev cj_1_16 : List Nat := RiscvArtifact.code_join_1_16
private theorem cj_1_16_len : cj_1_16.length = 128 := by
  show (cj_0_32 ++ cj_0_33).length = 128; rw [List.length_append, cj_0_32_len, cj_0_33_len]
private theorem get_cj_1_16 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2176) :
    cj_1_16[i - 2048]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2112
  · rw [show cj_1_16 = cj_0_32 ++ cj_0_33 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_32_len]; omega)]
    exact get_cj_0_32 i h1 hlt
  · rw [show cj_1_16 = cj_0_32 ++ cj_0_33 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_32_len]; omega),
        show i - 2048 - cj_0_32.length = i - 2112 by rw [cj_0_32_len]; omega]
    exact get_cj_0_33 i (by omega) h2
private abbrev cj_1_17 : List Nat := RiscvArtifact.code_join_1_17
private theorem cj_1_17_len : cj_1_17.length = 128 := by
  show (cj_0_34 ++ cj_0_35).length = 128; rw [List.length_append, cj_0_34_len, cj_0_35_len]
private theorem get_cj_1_17 (i : Nat) (h1 : 2176 ≤ i) (h2 : i < 2304) :
    cj_1_17[i - 2176]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2240
  · rw [show cj_1_17 = cj_0_34 ++ cj_0_35 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_34_len]; omega)]
    exact get_cj_0_34 i h1 hlt
  · rw [show cj_1_17 = cj_0_34 ++ cj_0_35 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_34_len]; omega),
        show i - 2176 - cj_0_34.length = i - 2240 by rw [cj_0_34_len]; omega]
    exact get_cj_0_35 i (by omega) h2
private abbrev cj_1_18 : List Nat := RiscvArtifact.code_join_1_18
private theorem cj_1_18_len : cj_1_18.length = 128 := by
  show (cj_0_36 ++ cj_0_37).length = 128; rw [List.length_append, cj_0_36_len, cj_0_37_len]
private theorem get_cj_1_18 (i : Nat) (h1 : 2304 ≤ i) (h2 : i < 2432) :
    cj_1_18[i - 2304]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2368
  · rw [show cj_1_18 = cj_0_36 ++ cj_0_37 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_36_len]; omega)]
    exact get_cj_0_36 i h1 hlt
  · rw [show cj_1_18 = cj_0_36 ++ cj_0_37 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_36_len]; omega),
        show i - 2304 - cj_0_36.length = i - 2368 by rw [cj_0_36_len]; omega]
    exact get_cj_0_37 i (by omega) h2
private abbrev cj_1_19 : List Nat := RiscvArtifact.code_join_1_19
private theorem cj_1_19_len : cj_1_19.length = 128 := by
  show (cj_0_38 ++ cj_0_39).length = 128; rw [List.length_append, cj_0_38_len, cj_0_39_len]
private theorem get_cj_1_19 (i : Nat) (h1 : 2432 ≤ i) (h2 : i < 2560) :
    cj_1_19[i - 2432]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2496
  · rw [show cj_1_19 = cj_0_38 ++ cj_0_39 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_38_len]; omega)]
    exact get_cj_0_38 i h1 hlt
  · rw [show cj_1_19 = cj_0_38 ++ cj_0_39 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_38_len]; omega),
        show i - 2432 - cj_0_38.length = i - 2496 by rw [cj_0_38_len]; omega]
    exact get_cj_0_39 i (by omega) h2
private abbrev cj_1_20 : List Nat := RiscvArtifact.code_join_1_20
private theorem cj_1_20_len : cj_1_20.length = 128 := by
  show (cj_0_40 ++ cj_0_41).length = 128; rw [List.length_append, cj_0_40_len, cj_0_41_len]
private theorem get_cj_1_20 (i : Nat) (h1 : 2560 ≤ i) (h2 : i < 2688) :
    cj_1_20[i - 2560]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2624
  · rw [show cj_1_20 = cj_0_40 ++ cj_0_41 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_40_len]; omega)]
    exact get_cj_0_40 i h1 hlt
  · rw [show cj_1_20 = cj_0_40 ++ cj_0_41 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_40_len]; omega),
        show i - 2560 - cj_0_40.length = i - 2624 by rw [cj_0_40_len]; omega]
    exact get_cj_0_41 i (by omega) h2
private abbrev cj_1_21 : List Nat := RiscvArtifact.code_join_1_21
private theorem cj_1_21_len : cj_1_21.length = 128 := by
  show (cj_0_42 ++ cj_0_43).length = 128; rw [List.length_append, cj_0_42_len, cj_0_43_len]
private theorem get_cj_1_21 (i : Nat) (h1 : 2688 ≤ i) (h2 : i < 2816) :
    cj_1_21[i - 2688]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2752
  · rw [show cj_1_21 = cj_0_42 ++ cj_0_43 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_42_len]; omega)]
    exact get_cj_0_42 i h1 hlt
  · rw [show cj_1_21 = cj_0_42 ++ cj_0_43 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_42_len]; omega),
        show i - 2688 - cj_0_42.length = i - 2752 by rw [cj_0_42_len]; omega]
    exact get_cj_0_43 i (by omega) h2
private abbrev cj_2_0 : List Nat := RiscvArtifact.code_join_2_0
private theorem cj_2_0_len : cj_2_0.length = 256 := by
  show (cj_1_0 ++ cj_1_1).length = 256; rw [List.length_append, cj_1_0_len, cj_1_1_len]
private theorem get_cj_2_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 256) :
    cj_2_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 128
  · rw [show cj_2_0 = cj_1_0 ++ cj_1_1 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_0_len]; omega)]
    exact get_cj_1_0 i h1 hlt
  · rw [show cj_2_0 = cj_1_0 ++ cj_1_1 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_0_len]; omega),
        show i - 0 - cj_1_0.length = i - 128 by rw [cj_1_0_len]; omega]
    exact get_cj_1_1 i (by omega) h2
private abbrev cj_2_1 : List Nat := RiscvArtifact.code_join_2_1
private theorem cj_2_1_len : cj_2_1.length = 256 := by
  show (cj_1_2 ++ cj_1_3).length = 256; rw [List.length_append, cj_1_2_len, cj_1_3_len]
private theorem get_cj_2_1 (i : Nat) (h1 : 256 ≤ i) (h2 : i < 512) :
    cj_2_1[i - 256]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 384
  · rw [show cj_2_1 = cj_1_2 ++ cj_1_3 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_2_len]; omega)]
    exact get_cj_1_2 i h1 hlt
  · rw [show cj_2_1 = cj_1_2 ++ cj_1_3 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_2_len]; omega),
        show i - 256 - cj_1_2.length = i - 384 by rw [cj_1_2_len]; omega]
    exact get_cj_1_3 i (by omega) h2
private abbrev cj_2_2 : List Nat := RiscvArtifact.code_join_2_2
private theorem cj_2_2_len : cj_2_2.length = 256 := by
  show (cj_1_4 ++ cj_1_5).length = 256; rw [List.length_append, cj_1_4_len, cj_1_5_len]
private theorem get_cj_2_2 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 768) :
    cj_2_2[i - 512]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 640
  · rw [show cj_2_2 = cj_1_4 ++ cj_1_5 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_4_len]; omega)]
    exact get_cj_1_4 i h1 hlt
  · rw [show cj_2_2 = cj_1_4 ++ cj_1_5 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_4_len]; omega),
        show i - 512 - cj_1_4.length = i - 640 by rw [cj_1_4_len]; omega]
    exact get_cj_1_5 i (by omega) h2
private abbrev cj_2_3 : List Nat := RiscvArtifact.code_join_2_3
private theorem cj_2_3_len : cj_2_3.length = 256 := by
  show (cj_1_6 ++ cj_1_7).length = 256; rw [List.length_append, cj_1_6_len, cj_1_7_len]
private theorem get_cj_2_3 (i : Nat) (h1 : 768 ≤ i) (h2 : i < 1024) :
    cj_2_3[i - 768]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 896
  · rw [show cj_2_3 = cj_1_6 ++ cj_1_7 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_6_len]; omega)]
    exact get_cj_1_6 i h1 hlt
  · rw [show cj_2_3 = cj_1_6 ++ cj_1_7 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_6_len]; omega),
        show i - 768 - cj_1_6.length = i - 896 by rw [cj_1_6_len]; omega]
    exact get_cj_1_7 i (by omega) h2
private abbrev cj_2_4 : List Nat := RiscvArtifact.code_join_2_4
private theorem cj_2_4_len : cj_2_4.length = 256 := by
  show (cj_1_8 ++ cj_1_9).length = 256; rw [List.length_append, cj_1_8_len, cj_1_9_len]
private theorem get_cj_2_4 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 1280) :
    cj_2_4[i - 1024]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1152
  · rw [show cj_2_4 = cj_1_8 ++ cj_1_9 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_8_len]; omega)]
    exact get_cj_1_8 i h1 hlt
  · rw [show cj_2_4 = cj_1_8 ++ cj_1_9 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_8_len]; omega),
        show i - 1024 - cj_1_8.length = i - 1152 by rw [cj_1_8_len]; omega]
    exact get_cj_1_9 i (by omega) h2
private abbrev cj_2_5 : List Nat := RiscvArtifact.code_join_2_5
private theorem cj_2_5_len : cj_2_5.length = 256 := by
  show (cj_1_10 ++ cj_1_11).length = 256; rw [List.length_append, cj_1_10_len, cj_1_11_len]
private theorem get_cj_2_5 (i : Nat) (h1 : 1280 ≤ i) (h2 : i < 1536) :
    cj_2_5[i - 1280]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1408
  · rw [show cj_2_5 = cj_1_10 ++ cj_1_11 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_10_len]; omega)]
    exact get_cj_1_10 i h1 hlt
  · rw [show cj_2_5 = cj_1_10 ++ cj_1_11 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_10_len]; omega),
        show i - 1280 - cj_1_10.length = i - 1408 by rw [cj_1_10_len]; omega]
    exact get_cj_1_11 i (by omega) h2
private abbrev cj_2_6 : List Nat := RiscvArtifact.code_join_2_6
private theorem cj_2_6_len : cj_2_6.length = 256 := by
  show (cj_1_12 ++ cj_1_13).length = 256; rw [List.length_append, cj_1_12_len, cj_1_13_len]
private theorem get_cj_2_6 (i : Nat) (h1 : 1536 ≤ i) (h2 : i < 1792) :
    cj_2_6[i - 1536]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1664
  · rw [show cj_2_6 = cj_1_12 ++ cj_1_13 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_12_len]; omega)]
    exact get_cj_1_12 i h1 hlt
  · rw [show cj_2_6 = cj_1_12 ++ cj_1_13 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_12_len]; omega),
        show i - 1536 - cj_1_12.length = i - 1664 by rw [cj_1_12_len]; omega]
    exact get_cj_1_13 i (by omega) h2
private abbrev cj_2_7 : List Nat := RiscvArtifact.code_join_2_7
private theorem cj_2_7_len : cj_2_7.length = 256 := by
  show (cj_1_14 ++ cj_1_15).length = 256; rw [List.length_append, cj_1_14_len, cj_1_15_len]
private theorem get_cj_2_7 (i : Nat) (h1 : 1792 ≤ i) (h2 : i < 2048) :
    cj_2_7[i - 1792]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1920
  · rw [show cj_2_7 = cj_1_14 ++ cj_1_15 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_14_len]; omega)]
    exact get_cj_1_14 i h1 hlt
  · rw [show cj_2_7 = cj_1_14 ++ cj_1_15 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_14_len]; omega),
        show i - 1792 - cj_1_14.length = i - 1920 by rw [cj_1_14_len]; omega]
    exact get_cj_1_15 i (by omega) h2
private abbrev cj_2_8 : List Nat := RiscvArtifact.code_join_2_8
private theorem cj_2_8_len : cj_2_8.length = 256 := by
  show (cj_1_16 ++ cj_1_17).length = 256; rw [List.length_append, cj_1_16_len, cj_1_17_len]
private theorem get_cj_2_8 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2304) :
    cj_2_8[i - 2048]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2176
  · rw [show cj_2_8 = cj_1_16 ++ cj_1_17 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_16_len]; omega)]
    exact get_cj_1_16 i h1 hlt
  · rw [show cj_2_8 = cj_1_16 ++ cj_1_17 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_16_len]; omega),
        show i - 2048 - cj_1_16.length = i - 2176 by rw [cj_1_16_len]; omega]
    exact get_cj_1_17 i (by omega) h2
private abbrev cj_2_9 : List Nat := RiscvArtifact.code_join_2_9
private theorem cj_2_9_len : cj_2_9.length = 256 := by
  show (cj_1_18 ++ cj_1_19).length = 256; rw [List.length_append, cj_1_18_len, cj_1_19_len]
private theorem get_cj_2_9 (i : Nat) (h1 : 2304 ≤ i) (h2 : i < 2560) :
    cj_2_9[i - 2304]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2432
  · rw [show cj_2_9 = cj_1_18 ++ cj_1_19 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_18_len]; omega)]
    exact get_cj_1_18 i h1 hlt
  · rw [show cj_2_9 = cj_1_18 ++ cj_1_19 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_18_len]; omega),
        show i - 2304 - cj_1_18.length = i - 2432 by rw [cj_1_18_len]; omega]
    exact get_cj_1_19 i (by omega) h2
private abbrev cj_2_10 : List Nat := RiscvArtifact.code_join_2_10
private theorem cj_2_10_len : cj_2_10.length = 256 := by
  show (cj_1_20 ++ cj_1_21).length = 256; rw [List.length_append, cj_1_20_len, cj_1_21_len]
private theorem get_cj_2_10 (i : Nat) (h1 : 2560 ≤ i) (h2 : i < 2816) :
    cj_2_10[i - 2560]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2688
  · rw [show cj_2_10 = cj_1_20 ++ cj_1_21 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_20_len]; omega)]
    exact get_cj_1_20 i h1 hlt
  · rw [show cj_2_10 = cj_1_20 ++ cj_1_21 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_20_len]; omega),
        show i - 2560 - cj_1_20.length = i - 2688 by rw [cj_1_20_len]; omega]
    exact get_cj_1_21 i (by omega) h2
private abbrev cj_3_0 : List Nat := RiscvArtifact.code_join_3_0
private theorem cj_3_0_len : cj_3_0.length = 512 := by
  show (cj_2_0 ++ cj_2_1).length = 512; rw [List.length_append, cj_2_0_len, cj_2_1_len]
private theorem get_cj_3_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 512) :
    cj_3_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 256
  · rw [show cj_3_0 = cj_2_0 ++ cj_2_1 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_2_0_len]; omega)]
    exact get_cj_2_0 i h1 hlt
  · rw [show cj_3_0 = cj_2_0 ++ cj_2_1 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_2_0_len]; omega),
        show i - 0 - cj_2_0.length = i - 256 by rw [cj_2_0_len]; omega]
    exact get_cj_2_1 i (by omega) h2
private abbrev cj_3_1 : List Nat := RiscvArtifact.code_join_3_1
private theorem cj_3_1_len : cj_3_1.length = 512 := by
  show (cj_2_2 ++ cj_2_3).length = 512; rw [List.length_append, cj_2_2_len, cj_2_3_len]
private theorem get_cj_3_1 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 1024) :
    cj_3_1[i - 512]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 768
  · rw [show cj_3_1 = cj_2_2 ++ cj_2_3 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_2_2_len]; omega)]
    exact get_cj_2_2 i h1 hlt
  · rw [show cj_3_1 = cj_2_2 ++ cj_2_3 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_2_2_len]; omega),
        show i - 512 - cj_2_2.length = i - 768 by rw [cj_2_2_len]; omega]
    exact get_cj_2_3 i (by omega) h2
private abbrev cj_3_2 : List Nat := RiscvArtifact.code_join_3_2
private theorem cj_3_2_len : cj_3_2.length = 512 := by
  show (cj_2_4 ++ cj_2_5).length = 512; rw [List.length_append, cj_2_4_len, cj_2_5_len]
private theorem get_cj_3_2 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 1536) :
    cj_3_2[i - 1024]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1280
  · rw [show cj_3_2 = cj_2_4 ++ cj_2_5 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_2_4_len]; omega)]
    exact get_cj_2_4 i h1 hlt
  · rw [show cj_3_2 = cj_2_4 ++ cj_2_5 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_2_4_len]; omega),
        show i - 1024 - cj_2_4.length = i - 1280 by rw [cj_2_4_len]; omega]
    exact get_cj_2_5 i (by omega) h2
private abbrev cj_3_3 : List Nat := RiscvArtifact.code_join_3_3
private theorem cj_3_3_len : cj_3_3.length = 512 := by
  show (cj_2_6 ++ cj_2_7).length = 512; rw [List.length_append, cj_2_6_len, cj_2_7_len]
private theorem get_cj_3_3 (i : Nat) (h1 : 1536 ≤ i) (h2 : i < 2048) :
    cj_3_3[i - 1536]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1792
  · rw [show cj_3_3 = cj_2_6 ++ cj_2_7 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_2_6_len]; omega)]
    exact get_cj_2_6 i h1 hlt
  · rw [show cj_3_3 = cj_2_6 ++ cj_2_7 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_2_6_len]; omega),
        show i - 1536 - cj_2_6.length = i - 1792 by rw [cj_2_6_len]; omega]
    exact get_cj_2_7 i (by omega) h2
private abbrev cj_3_4 : List Nat := RiscvArtifact.code_join_3_4
private theorem cj_3_4_len : cj_3_4.length = 512 := by
  show (cj_2_8 ++ cj_2_9).length = 512; rw [List.length_append, cj_2_8_len, cj_2_9_len]
private theorem get_cj_3_4 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2560) :
    cj_3_4[i - 2048]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2304
  · rw [show cj_3_4 = cj_2_8 ++ cj_2_9 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_2_8_len]; omega)]
    exact get_cj_2_8 i h1 hlt
  · rw [show cj_3_4 = cj_2_8 ++ cj_2_9 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_2_8_len]; omega),
        show i - 2048 - cj_2_8.length = i - 2304 by rw [cj_2_8_len]; omega]
    exact get_cj_2_9 i (by omega) h2
private abbrev cj_3_5 : List Nat := RiscvArtifact.code_join_3_5
private theorem cj_3_5_len : cj_3_5.length = 277 := by
  show (cj_2_10 ++ c_88).length = 277; rw [List.length_append, cj_2_10_len, c_88_len]
private theorem get_cj_3_5 (i : Nat) (h1 : 2560 ≤ i) (h2 : i < 2837) :
    cj_3_5[i - 2560]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2816
  · rw [show cj_3_5 = cj_2_10 ++ c_88 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_2_10_len]; omega)]
    exact get_cj_2_10 i h1 hlt
  · rw [show cj_3_5 = cj_2_10 ++ c_88 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_2_10_len]; omega),
        show i - 2560 - cj_2_10.length = i - 2816 by rw [cj_2_10_len]; omega]
    exact get_c_88 i (by omega) h2
private abbrev cj_4_0 : List Nat := RiscvArtifact.code_join_4_0
private theorem cj_4_0_len : cj_4_0.length = 1024 := by
  show (cj_3_0 ++ cj_3_1).length = 1024; rw [List.length_append, cj_3_0_len, cj_3_1_len]
private theorem get_cj_4_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 1024) :
    cj_4_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 512
  · rw [show cj_4_0 = cj_3_0 ++ cj_3_1 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_3_0_len]; omega)]
    exact get_cj_3_0 i h1 hlt
  · rw [show cj_4_0 = cj_3_0 ++ cj_3_1 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_3_0_len]; omega),
        show i - 0 - cj_3_0.length = i - 512 by rw [cj_3_0_len]; omega]
    exact get_cj_3_1 i (by omega) h2
private abbrev cj_4_1 : List Nat := RiscvArtifact.code_join_4_1
private theorem cj_4_1_len : cj_4_1.length = 1024 := by
  show (cj_3_2 ++ cj_3_3).length = 1024; rw [List.length_append, cj_3_2_len, cj_3_3_len]
private theorem get_cj_4_1 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 2048) :
    cj_4_1[i - 1024]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1536
  · rw [show cj_4_1 = cj_3_2 ++ cj_3_3 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_3_2_len]; omega)]
    exact get_cj_3_2 i h1 hlt
  · rw [show cj_4_1 = cj_3_2 ++ cj_3_3 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_3_2_len]; omega),
        show i - 1024 - cj_3_2.length = i - 1536 by rw [cj_3_2_len]; omega]
    exact get_cj_3_3 i (by omega) h2
private abbrev cj_4_2 : List Nat := RiscvArtifact.code_join_4_2
private theorem cj_4_2_len : cj_4_2.length = 789 := by
  show (cj_3_4 ++ cj_3_5).length = 789; rw [List.length_append, cj_3_4_len, cj_3_5_len]
private theorem get_cj_4_2 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2837) :
    cj_4_2[i - 2048]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2560
  · rw [show cj_4_2 = cj_3_4 ++ cj_3_5 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_3_4_len]; omega)]
    exact get_cj_3_4 i h1 hlt
  · rw [show cj_4_2 = cj_3_4 ++ cj_3_5 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_3_4_len]; omega),
        show i - 2048 - cj_3_4.length = i - 2560 by rw [cj_3_4_len]; omega]
    exact get_cj_3_5 i (by omega) h2
private abbrev cj_5_0 : List Nat := RiscvArtifact.code_join_5_0
private theorem cj_5_0_len : cj_5_0.length = 2048 := by
  show (cj_4_0 ++ cj_4_1).length = 2048; rw [List.length_append, cj_4_0_len, cj_4_1_len]
private theorem get_cj_5_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 2048) :
    cj_5_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1024
  · rw [show cj_5_0 = cj_4_0 ++ cj_4_1 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_4_0_len]; omega)]
    exact get_cj_4_0 i h1 hlt
  · rw [show cj_5_0 = cj_4_0 ++ cj_4_1 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_4_0_len]; omega),
        show i - 0 - cj_4_0.length = i - 1024 by rw [cj_4_0_len]; omega]
    exact get_cj_4_1 i (by omega) h2
private abbrev cj_6_0 : List Nat := RiscvArtifact.code_join_6_0
private theorem cj_6_0_len : cj_6_0.length = 2837 := by
  show (cj_5_0 ++ cj_4_2).length = 2837; rw [List.length_append, cj_5_0_len, cj_4_2_len]
private theorem get_cj_6_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 2837) :
    cj_6_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2048
  · rw [show cj_6_0 = cj_5_0 ++ cj_4_2 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_5_0_len]; omega)]
    exact get_cj_5_0 i h1 hlt
  · rw [show cj_6_0 = cj_5_0 ++ cj_4_2 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_5_0_len]; omega),
        show i - 0 - cj_5_0.length = i - 2048 by rw [cj_5_0_len]; omega]
    exact get_cj_4_2 i (by omega) h2

theorem image_code_eq : image.code = cj_6_0.map (BitVec.ofNat 32) := rfl
theorem image_code_len : image.code.length = codeLen := by
  rw [image_code_eq, List.length_map, cj_6_0_len]; rfl

theorem root_getElem?_eq (i : Nat) (hi : i < codeLen) :
    (image.code[i]?).bind decodeInstruction = ((getChunk (i / 32))[i % 32]?).bind (fun w => decodeInstruction (BitVec.ofNat 32 w)) := by
  rw [image_code_eq, List.getElem?_map, show i = i - 0 from rfl, get_cj_6_0 i (Nat.zero_le _) hi]
  cases (getChunk (i / 32))[i % 32]? <;> rfl

end HermiteSVP.Gen
end Submission_Code
