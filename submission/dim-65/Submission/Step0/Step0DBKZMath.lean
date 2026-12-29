import Submission.Step0.FPArith65
import Submission.Step0.FPTSq65
import Submission.Step0.GenFPEuclidSub
import Submission.Step0Base.AnthropicLattice.FPDBKZBridge
import Submission.Step0Base.FPDualMath
import Submission.Math.Blichfeldt1914
import Submission.Math.CohnElkies65.CohnElkiesData28

/-!
# Step 0 `UVec-DBKZ(16 / 28)` & Prefix-Drop Mathematical Bridge (`Step0DBKZMath`)

Pure mathematical bridge connecting:
1. `Blichfeldt.blichfeldt_svp_sq` (`1 ≤ q ≤ 28`, specifically `q = 16` with `h_16 ≤ 177593 / 100000`)
   and `CohnElkiesData.ceBound_28` (`q = 28` with `h_28 ≤ √(448924 / 100000)`), for BOTH primal
   and dual projected sublattices (`exists_short_primal_*`, `exists_short_dual_*`).
2. Parameterized `primal_blockStep_gen` & `dual_blockStep_gen` turning `fpEnum` + `fpEuclidPrimal` /
   `fpEuclidDual` into `DualBKZ.BlockStep` and directly advancing `FPArith65.UVecOptValid` on
   `y C m := (1 / 2) * DualBKZ.dev C m` (matching `UVecDim65Cert` factor-for-factor!).
3. Complete tour & run composition for:
   - `S8` inner `UVec-DBKZ(16, T = 2)` (`17 ≤ q ≤ 28`, primal & dual-mirror),
   - Small-`k` (`2 ≤ k ≤ 28` direct SVP & `29 ≤ k ≤ 39` `UVec-DBKZ(28, T = 2)` → `γ ≤ 2951234 / 1000000`),
   - Step 0 (`40 ≤ m ≤ 65`, `UVec-DBKZ(28, T = 4)` + no prefix drop → `b_max(m)` bound from
     `bmaxLogBound m` + `certifiedTSq` + `det_sq_fp32` bounds!).

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Submission.Step0

open scoped BigOperators Matrix
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP HermiteSVP.Blichfeldt HermiteSVP.Bkz.CohnElkiesData
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.AnthropicLattice.FPDBKZ
open Submission.Step0.UVecDim65Cert

-- =====================================================================
-- Section 1: Normalized Half-Deviation `halfDev` & `BlockStep` → `UVecOptValid`
-- =====================================================================

/-- Half-deviation `halfDev C m = (1 / 2) * dev C m = log det(L_{[0,m)}) - (m / n) log det(L)`. -/
noncomputable def halfDev {n : Nat} (C : Basis n) (m : Nat) : ℝ :=
  (1 / 2 : ℝ) * dev C m

theorem halfDev_one_exp {n : Nat} (hn : 1 ≤ n) {C : Basis n} (hC : C.det ≠ 0) :
    Real.exp (halfDev C 1) = Real.sqrt (gsSq C 0) / (|(C.det : ℝ)|) ^ ((1 : ℝ) / (n : ℝ)) := by
  have hgs0 : 0 < gsSq C 0 := gsSq_pos hC 0
  have hdet_pos : (0 : ℝ) < |(C.det : ℝ)| := abs_pos.mpr (by exact_mod_cast hC)
  have hvol1 : vol C 1 = gsSq C 0 := by
    have h := vol_div_eq_prod_gsSq hC 0 1
    rw [vol_zero, div_one, Finset.prod_range_one, Nat.add_zero] at h
    exact h
  have hvoln : vol C n = (C.det : ℝ) ^ 2 := vol_self C
  have hlog1 : logVol C 1 = Real.log (gsSq C 0) := by unfold logVol; rw [hvol1]
  have hlogn : logVol C n = 2 * Real.log |(C.det : ℝ)| := by
    unfold logVol; rw [hvoln, ← sq_abs, Real.log_pow]; push_cast; ring
  have hdev1 : halfDev C 1 = Real.log (Real.sqrt (gsSq C 0)) - ((1 : ℝ) / (n : ℝ)) * Real.log |(C.det : ℝ)| := by
    unfold halfDev dev; rw [hlog1, hlogn, Real.log_sqrt hgs0.le]; push_cast; ring
  rw [hdev1, Real.exp_sub, Real.exp_log (Real.sqrt_pos.mpr hgs0),
      show ((1 : ℝ) / (n : ℝ)) * Real.log |(C.det : ℝ)| = Real.log |(C.det : ℝ)| * ((1 : ℝ) / (n : ℝ)) by ring,
      ← Real.rpow_def_of_pos hdet_pos]

/-- `halfDev` after an `α`-LLL basis satisfies `uvecOptValid_initLLL`'s `hinit` hypothesis! -/
theorem halfDev_le_of_lll {n : Nat} (hn : 1 ≤ n) {C : Basis n} (hC : C.det ≠ 0)
    {alpha : ℝ} (hα : 1 ≤ alpha)
    (hstep : ∀ j, j + 1 < n → gsSq C j ≤ alpha * gsSq C (j + 1)) :
    ∀ m ≤ n, halfDev C m ≤ ((m : ℝ) * ((n - m : Nat) : ℝ) / 4) * Real.log alpha := by
  have hgs_pos : ∀ j < n, 0 < gsSq C j := fun j _ => gsSq_pos hC j
  have hlog_step : ∀ j, j + 1 < n → Real.log (gsSq C j) - Real.log (gsSq C (j + 1)) ≤ Real.log alpha := fun j hj => by
    have h1 := hgs_pos j (by omega)
    have h2 := hgs_pos (j + 1) hj
    rw [← Real.log_div h1.ne' h2.ne']
    exact Real.log_le_log (div_pos h1 h2) ((div_le_iff₀ h2).mpr (by linarith [hstep j hj]))
  have hlog_diff : ∀ i j, i ≤ j → j < n →
      Real.log (gsSq C i) - Real.log (gsSq C j) ≤ ((j - i : Nat) : ℝ) * Real.log alpha := by
    intro i j hij hj
    induction j with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0; simp only [sub_self, Nat.sub_self, Nat.cast_zero, zero_mul, le_refl]
    | succ j ih =>
      by_cases hij' : i ≤ j
      · have h1 := ih hij' (by omega)
        have h2 := hlog_step j hj
        have hcast : ((j + 1 - i : Nat) : ℝ) = ((j - i : Nat) : ℝ) + 1 := by exact_mod_cast (by omega : j + 1 - i = (j - i) + 1)
        rw [hcast]; linarith
      · have heq : i = j + 1 := by omega
        subst heq; simp only [sub_self, Nat.sub_self, Nat.cast_zero, zero_mul, le_refl]
  have hlogVol_eq : ∀ m ≤ n, logVol C m = ∑ j ∈ Finset.range m, Real.log (gsSq C j) := fun m hm => by
    have h := logVol_sub_eq_log_prod_gsSq hC 0 m
    have h0 : logVol C 0 = 0 := by unfold logVol; rw [vol_zero, Real.log_one]
    rw [h0, sub_zero, Nat.zero_add] at h
    have hprod : (∏ j ∈ Finset.range m, gsSq C (0 + j)) = ∏ j ∈ Finset.range m, gsSq C j :=
      Finset.prod_congr rfl fun j _ => by rw [Nat.zero_add]
    rw [h, hprod, Real.log_prod fun j hj => (hgs_pos j (by have := Finset.mem_range.mp hj; omega)).ne']
  intro m hm
  unfold halfDev dev
  rw [hlogVol_eq m hm, hlogVol_eq n le_rfl]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsplit : ∑ j ∈ Finset.range n, Real.log (gsSq C j) =
      (∑ i ∈ Finset.range m, Real.log (gsSq C i)) + ∑ j ∈ Finset.Ico m n, Real.log (gsSq C j) := by
    rw [← Finset.sum_range_add_sum_Ico _ hm]
  have hnum : (n : ℝ) * (∑ i ∈ Finset.range m, Real.log (gsSq C i)) -
      (m : ℝ) * (∑ j ∈ Finset.range n, Real.log (gsSq C j)) =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico m n, (Real.log (gsSq C i) - Real.log (gsSq C j)) := by
    rw [hsplit]
    have hcard_Ico : ((Finset.Ico m n).card : ℝ) = (n : ℝ) - (m : ℝ) := by
      rw [Nat.card_Ico]; exact Nat.cast_sub hm
    have hcard_rng : ((Finset.range m).card : ℝ) = (m : ℝ) := by rw [Finset.card_range]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_Ico, hcard_rng,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hsum_le : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico m n, (Real.log (gsSq C i) - Real.log (gsSq C j)) ≤
      ((n : ℝ) * ((m : ℝ) * ((n - m : Nat) : ℝ) / 2)) * Real.log alpha := by
    have hstep1 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico m n, (Real.log (gsSq C i) - Real.log (gsSq C j)) ≤
        ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico m n, (((j - i : Nat) : ℝ) * Real.log alpha) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => by
        have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_Ico.mp hj
        exact hlog_diff i j (by omega) hj'.2
    have hji_sum : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico m n, ((j - i : Nat) : ℝ) =
        (n : ℝ) * ((m : ℝ) * ((n - m : Nat) : ℝ) / 2) := by
      have hcast_ji : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.Ico m n,
          ((j - i : Nat) : ℝ) = (j : ℝ) - (i : ℝ) := fun i hi j hj => by
        have hi' := Finset.mem_range.mp hi; have hj' := Finset.mem_Ico.mp hj
        exact Nat.cast_sub (by omega)
      have h1 : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico m n, ((j - i : Nat) : ℝ) =
          ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico m n, ((j : ℝ) - (i : ℝ)) :=
        Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hcast_ji i hi j hj
      rw [h1]
      have hsum_rng : ∀ k : Nat, ∑ t ∈ Finset.range k, (t : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := fun k => by
        induction k with
        | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_div]
        | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      have hsum_Ico : ∑ j ∈ Finset.Ico m n, (j : ℝ) =
          (n : ℝ) * ((n : ℝ) - 1) / 2 - (m : ℝ) * ((m : ℝ) - 1) / 2 := by
        have := Finset.sum_range_add_sum_Ico (fun t : Nat => (t : ℝ)) hm
        rw [hsum_rng n, hsum_rng m] at this; linarith
      have hcard_Ico : ((Finset.Ico m n).card : ℝ) = (n : ℝ) - (m : ℝ) := by rw [Nat.card_Ico]; exact Nat.cast_sub hm
      have hcard_rng : ((Finset.range m).card : ℝ) = (m : ℝ) := by rw [Finset.card_range]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_Ico, hcard_rng,
        ← Finset.mul_sum, ← Finset.sum_mul, hsum_Ico, hsum_rng m]
      rw [Nat.cast_sub hm]; ring
    calc _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico m n, (((j - i : Nat) : ℝ) * Real.log alpha) := hstep1
      _ = (∑ i ∈ Finset.range m, ∑ j ∈ Finset.Ico m n, ((j - i : Nat) : ℝ)) * Real.log alpha := by
            simp only [← Finset.sum_mul]
      _ = _ := by rw [hji_sum]
  have hdiv : (∑ i ∈ Finset.range m, Real.log (gsSq C i)) -
      (m : ℝ) / (n : ℝ) * (∑ j ∈ Finset.range n, Real.log (gsSq C j)) ≤
      ((m : ℝ) * ((n - m : Nat) : ℝ) / 2) * Real.log alpha := by
    have hrew : (∑ i ∈ Finset.range m, Real.log (gsSq C i)) -
        (m : ℝ) / (n : ℝ) * (∑ j ∈ Finset.range n, Real.log (gsSq C j)) =
        ((n : ℝ) * (∑ i ∈ Finset.range m, Real.log (gsSq C i)) -
          (m : ℝ) * (∑ j ∈ Finset.range n, Real.log (gsSq C j))) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hrew, div_le_iff₀ hn_pos, hnum]; linarith [hsum_le]
  linarith

/-- Advance `UVecOptValid` by one Primal `BlockStep`! -/
theorem uvecOptValid_of_primalBlockStep {n beta logH a : Nat} {h : ℝ} {C C' : Basis n}
    {U : List (Option Nat)} (hbeta : 2 ≤ beta) (ha : a + beta ≤ n)
    (hlogH : Real.log h ≤ (logH : ℝ) / (SCALE : ℝ))
    (hvalid : UVecOptValid n (halfDev C) U)
    (hstep : BlockStep h (beta - 1) a (a + 1) a (a + beta) C C') :
    UVecOptValid n (halfDev C') (stepPrimalOpt beta logH a U) := by
  have hka : (beta - 1) + 1 + a = a + beta := by omega
  have hka_le : (beta - 1) + 1 + a ≤ n := by omega
  refine stepPrimalOpt_valid hbeta ha hvalid
    (fun m hm hout => by
      have h1 := hstep.dev_outside hka_le hm (by omega)
      unfold halfDev; linarith)
    ?_
  have hb_pos : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (by omega : 0 < beta)
  have havg : ((a + 1 : Nat) : ℝ) = (a : ℝ) + (((a + beta : Nat) : ℝ) - (a : ℝ)) / (((beta - 1 : Nat) : ℝ) + 1) := by
    have h1 : ((beta - 1 : Nat) : ℝ) + 1 = (beta : ℝ) := by exact_mod_cast (by omega : (beta - 1) + 1 = beta)
    rw [h1]; push_cast; field_simp [hb_pos.ne']; ring
  have hgain := hstep.dev_gain hka_le havg
  have h1 : ((beta - 1 : Nat) : ℝ) + 1 = (beta : ℝ) := by exact_mod_cast (by omega : (beta - 1) + 1 = beta)
  rw [h1] at hgain
  unfold halfDev
  have halg : (1 / 2 : ℝ) * (dev C a + (2 * Real.log h + (dev C (a + beta) - dev C a) / (beta : ℝ))) =
      (((beta - 1 : Nat) : ℝ) / (beta : ℝ)) * ((1 / 2 : ℝ) * dev C a) +
        (1 / (beta : ℝ)) * ((1 / 2 : ℝ) * dev C (a + beta)) + Real.log h := by
    have hbm1 : ((beta - 1 : Nat) : ℝ) = (beta : ℝ) - 1 := by linarith
    rw [hbm1]; field_simp [hb_pos.ne']; ring
  linarith

/-- Advance `UVecOptValid` by one Dual `BlockStep`! -/
theorem uvecOptValid_of_dualBlockStep {n beta logH a : Nat} {h : ℝ} {C C' : Basis n}
    {U : List (Option Nat)} (hbeta : 2 ≤ beta) (ha : a + beta ≤ n)
    (hlogH : Real.log h ≤ (logH : ℝ) / (SCALE : ℝ))
    (hvalid : UVecOptValid n (halfDev C) U)
    (hstep : BlockStep h (beta - 1) a (a + beta - 1) (a + beta) a C C') :
    UVecOptValid n (halfDev C') (stepDualOpt beta logH a U) := by
  have hka_le : (beta - 1) + 1 + a ≤ n := by omega
  refine stepDualOpt_valid hbeta ha hvalid
    (fun m hm hout => by
      have h1 := hstep.dev_outside hka_le hm (by omega)
      unfold halfDev; linarith)
    ?_
  have hb_pos : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (by omega : 0 < beta)
  have h1 : ((beta - 1 : Nat) : ℝ) + 1 = (beta : ℝ) := by exact_mod_cast (by omega : (beta - 1) + 1 = beta)
  have havg : ((a + beta - 1 : Nat) : ℝ) = ((a + beta : Nat) : ℝ) + ((a : ℝ) - ((a + beta : Nat) : ℝ)) / (((beta - 1 : Nat) : ℝ) + 1) := by
    rw [h1]
    have hsub : ((a + beta - 1 : Nat) : ℝ) = (a : ℝ) + (beta : ℝ) - 1 := by
      have := Nat.cast_sub (R := ℝ) (show 1 ≤ a + beta by omega); push_cast at this ⊢; linarith
    rw [hsub]; push_cast; field_simp [hb_pos.ne']; ring
  have hgain := hstep.dev_gain hka_le havg
  rw [h1] at hgain
  unfold halfDev
  have halg : (1 / 2 : ℝ) * (dev C (a + beta) + (2 * Real.log h + (dev C a - dev C (a + beta)) / (beta : ℝ))) =
      (1 / (beta : ℝ)) * ((1 / 2 : ℝ) * dev C a) +
        (((beta - 1 : Nat) : ℝ) / (beta : ℝ)) * ((1 / 2 : ℝ) * dev C (a + beta)) + Real.log h := by
    have hbm1 : ((beta - 1 : Nat) : ℝ) = (beta : ℝ) - 1 := by linarith
    rw [hbm1]; field_simp [hb_pos.ne']; ring
  linarith

-- =====================================================================
-- Section 2: Unified Upper-Triangular Primal & Dual Short-Vector Existence
-- (Covers BOTH `Blichfeldt1914` for `1 ≤ q ≤ 28` AND `CohnElkiesData28`!)
-- =====================================================================

/-- Helper: build the upper-triangular primal GSO matrix `R_primal (i, j) = √(gsSq (a+i)) · μ_{a+j, a+i}`
for `i ≤ j` (`0` for `j < i`) and link its squared column-combination norm to `fpProjQForm`! -/
private theorem primal_ut_matrix_eq {k a q : Nat} {R : Fin k → Fin k → Int}
    (haq : a + q ≤ k) (hdet : (Matrix.of R).det ≠ 0) :
    let U : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun i j =>
      if i.val < j.val then Real.sqrt (gsSq (rowToCol R) (a + i.val)) * (gsMuQ R (a + j.val) (a + i.val) (by omega) (by omega) : ℝ)
      else if i = j then Real.sqrt (gsSq (rowToCol R) (a + i.val)) else 0
    U.IsUpperTriangular ∧
    (∀ i : Fin q, 0 < U i i) ∧
    (∀ i : Fin q, U i i ^ 2 = gsSq (rowToCol R) (a + i.val)) ∧
    U.det = ∏ i : Fin q, Real.sqrt (gsSq (rowToCol R) (a + i.val)) ∧
    (∀ v : Fin q → ℤ,
      let y : Nat → Int := fun t => if ht : t < q then v ⟨t, ht⟩ else 0
      ∑ i : Fin q, (∑ j ∈ Finset.Ici i, U i j * (v j : ℝ)) ^ 2 = (fpProjQForm R a q haq y : ℝ)) ∧
    (∀ v : Fin q → ℤ,
      ∑ i : Fin q, (U.mulVec (fun j => (v j : ℝ)) i) ^ 2 =
        ∑ i : Fin q, (∑ j ∈ Finset.Ici i, U i j * (v j : ℝ)) ^ 2) := by
  intro U
  have hgs_pos : ∀ i : Fin q, 0 < gsSq (rowToCol R) (a + i.val) := fun i => by
    rw [gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
    exact_mod_cast (bStar_props R hdet (a + i.val) (by omega)).2.1
  have hut : U.IsUpperTriangular := by
    intro i j hij
    simp only [U, Matrix.of_apply]
    have hlt : j.val < i.val := hij
    rw [if_neg (by omega), if_neg (fun h => by have := congrArg Fin.val h; omega)]
  have hdiag : ∀ i : Fin q, U i i = Real.sqrt (gsSq (rowToCol R) (a + i.val)) := fun i => by
    simp only [U, Matrix.of_apply, lt_irrefl, ↓reduceIte]
  refine ⟨hut, fun i => by rw [hdiag i]; exact Real.sqrt_pos.mpr (hgs_pos i),
    fun i => by rw [hdiag i, Real.sq_sqrt (hgs_pos i).le],
    by rw [Matrix.det_of_isUpperTriangular hut]; exact Finset.prod_congr rfl fun i _ => hdiag i,
    ?_, ?_⟩
  · intro v y
    have hterm : ∀ i : Fin q,
        (∑ j ∈ Finset.Ici i, U i j * (v j : ℝ)) ^ 2 =
          gsSq (rowToCol R) (a + i.val) *
            ((v i : ℝ) + ∑ t ∈ Finset.Ico (i.val + 1) q,
              if ht : t < q then (gsMuQ R (a + t) (a + i.val) (by omega) (by omega) : ℝ) * (y t : ℝ) else 0) ^ 2 := by
      intro i
      have hsum_eq : ∑ j ∈ Finset.Ici i, U i j * (v j : ℝ) =
          Real.sqrt (gsSq (rowToCol R) (a + i.val)) *
            ((v i : ℝ) + ∑ t ∈ Finset.Ico (i.val + 1) q,
              if ht : t < q then (gsMuQ R (a + t) (a + i.val) (by omega) (by omega) : ℝ) * (y t : ℝ) else 0) := by
        have hmem : i ∈ Finset.Ici i := Finset.mem_Ici.mpr le_rfl
        rw [← Finset.add_sum_erase _ _ hmem, hdiag i, mul_add]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j.val)
          (fun j hj => by
            have h1 := (Finset.mem_erase.mp hj).1
            have h2 := Finset.mem_Ici.mp (Finset.mem_erase.mp hj).2
            have hlt : i.val < j.val := lt_of_le_of_ne h2 (fun h => h1 (Fin.ext h.symm))
            exact Finset.mem_Ico.mpr ⟨by omega, j.isLt⟩)
          (fun j1 _ j2 _ h => Fin.ext h)
          (fun t ht => ⟨⟨t, (Finset.mem_Ico.mp ht).2⟩,
            Finset.mem_erase.mpr ⟨fun h => by have h' := congrArg Fin.val h; dsimp at h'; have := (Finset.mem_Ico.mp ht).1; omega,
              Finset.mem_Ici.mpr (show i.val ≤ t by have := (Finset.mem_Ico.mp ht).1; omega)⟩, rfl⟩)
          (fun j hj => by
            have h1 := (Finset.mem_erase.mp hj).1
            have h2 := Finset.mem_Ici.mp (Finset.mem_erase.mp hj).2
            have hlt : i.val < j.val := lt_of_le_of_ne h2 (fun h => h1 (Fin.ext h.symm))
            simp only [U, Matrix.of_apply, hlt, ↓reduceIte, y, j.isLt, dite_true, Fin.eta]
            ring)
      rw [hsum_eq, mul_pow, Real.sq_sqrt (hgs_pos i).le]
    have hqform : (fpProjQForm R a q haq y : ℝ) =
        ∑ r ∈ Finset.range q, if hr : r < q then
          gsSq (rowToCol R) (a + r) *
            ((y r : ℝ) + ∑ t ∈ Finset.Ico (r + 1) q,
              if ht : t < q then (gsMuQ R (a + t) (a + r) (by omega) (by omega) : ℝ) * (y t : ℝ) else 0) ^ 2 else 0 := by
      unfold fpProjQForm
      rw [Rat.cast_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Finset.mem_range.mp hr
      rw [dite_eq_left hr', dite_eq_left hr', gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
      push_cast
      congr 1; apply congrArg (· ^ 2); congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero, mul_comm]
    rw [hqform, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dite_eq_left i.isLt, hterm i]
    simp only [y, i.isLt, dite_true, Fin.eta]
  · intro v
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.Ici i))]
    intro j _ hnot
    have hlt : j < i := not_le.mp (by simpa only [Finset.mem_Ici] using hnot)
    rw [hut hlt, zero_mul]

/-- Helper: build the upper-triangular reversed dual GSO matrix `R_dual` for `[a, a + q)` and link
its squared column-combination norm to `dualVecOfU`! -/
private theorem dual_ut_matrix_eq {k a q : Nat} {R : Fin k → Fin k → Int}
    (haq : a + q ≤ k) (hdet : (Matrix.of R).det ≠ 0) :
    ∃ U : Matrix (Fin q) (Fin q) ℝ,
      U.IsUpperTriangular ∧
      (∀ s' : Fin q, 0 < U s' s') ∧
      (∀ s' : Fin q, U s' s' ^ 2 = (gsSq (rowToCol R) (a + (q - 1 - s'.val)))⁻¹) ∧
      U.det = ∏ s' : Fin q, (Real.sqrt (gsSq (rowToCol R) (a + (q - 1 - s'.val))))⁻¹ ∧
      (∀ v : Fin q → ℤ,
        let z : Nat → Int := fun t => if ht : t < q then v ⟨t, ht⟩ else 0
        ∑ s' : Fin q, (∑ t' ∈ Finset.Ici s', U s' t' * (v t' : ℝ)) ^ 2 =
          ∑ c : Fin k, dualVecOfU R a q haq (fun r => (z (q - 1 - r) : ℝ)) c ^ 2) ∧
      (∀ v : Fin q → ℤ,
        ∑ s' : Fin q, (U.mulVec (fun t' => (v t' : ℝ)) s') ^ 2 =
          ∑ s' : Fin q, (∑ t' ∈ Finset.Ici s', U s' t' * (v t' : ℝ)) ^ 2) := by
  let L : Nat → Nat → ℝ := fun i j =>
    if h : i < q ∧ j < q then (gsMuQ R (a + i) (a + j) (by omega) (by omega) : ℝ) else 0
  let Lmat : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun s t =>
    if t.val < s.val then L s.val t.val else if s = t then 1 else 0
  let U : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun s' t' =>
    (Real.sqrt (gsSq (rowToCol R) (a + (q - 1 - s'.val))))⁻¹ *
      Lmat⁻¹ ⟨q - 1 - s'.val, by omega⟩ ⟨q - 1 - t'.val, by omega⟩
  refine ⟨U, ?_⟩
  have hgs_pos : ∀ r : Fin q, 0 < gsSq (rowToCol R) (a + r.val) := fun r => by
    rw [gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
    exact_mod_cast (bStar_props R hdet (a + r.val) (by omega)).2.1
  have hLt_ut : Lmatᵀ.IsUpperTriangular := by
    intro s t hst
    simp only [Lmat, Matrix.transpose_apply, Matrix.of_apply]
    have hlt : t.val < s.val := hst
    rw [if_neg (by omega), if_neg (fun h => by have := congrArg Fin.val h; omega)]
  have hLdet : Lmat.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hLt_ut]
    refine Finset.prod_eq_one fun s _ => by simp only [Lmat, Matrix.transpose_apply, Matrix.of_apply, lt_irrefl, ↓reduceIte]
  have hLunit : IsUnit Lmat.det := by rw [hLdet]; exact isUnit_one
  have hLinv_mul : Lmat * Lmat⁻¹ = 1 := Matrix.mul_nonsing_inv Lmat hLunit
  have hLinv_lt : ∀ s t : Fin q, s.val < t.val → Lmat⁻¹ s t = 0 := by
    intro s
    induction hval : s.val using Nat.strongRecOn generalizing s with
    | ind n ih =>
      intro t hst
      have hmul := congrArg (fun M => M s t) hLinv_mul
      rw [Matrix.mul_apply, Matrix.one_apply_ne (fun h => by subst h; exact lt_irrefl _ (by rw [← hval] at hst; exact hst))] at hmul
      have hmem : s ∈ (Finset.univ : Finset (Fin q)) := Finset.mem_univ s
      rw [← Finset.add_sum_erase _ _ hmem] at hmul
      have hdiag : Lmat s s = 1 := by simp only [Lmat, Matrix.of_apply, lt_irrefl, ↓reduceIte]
      have hrest : ∑ r ∈ Finset.univ.erase s, Lmat s r * Lmat⁻¹ r t = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hne : r ≠ s := (Finset.mem_erase.mp hr).1
        by_cases hrs : r.val < s.val
        · rw [ih r.val (by omega) r rfl t (by omega), mul_zero]
        · have h0 : Lmat s r = 0 := by
            simp only [Lmat, Matrix.of_apply, hrs, ↓reduceIte, hne.symm]
          rw [h0, zero_mul]
      rw [hdiag, one_mul, hrest, add_zero] at hmul
      exact hmul
  have hLinv_diag : ∀ s : Fin q, Lmat⁻¹ s s = 1 := fun s => by
    have hmul := congrArg (fun M => M s s) hLinv_mul
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hmul
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at hmul
    have hdiag : Lmat s s = 1 := by simp only [Lmat, Matrix.of_apply, lt_irrefl, ↓reduceIte]
    have hrest : ∑ r ∈ Finset.univ.erase s, Lmat s r * Lmat⁻¹ r s = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hne : r ≠ s := (Finset.mem_erase.mp hr).1
      by_cases hrs : r.val < s.val
      · rw [hLinv_lt r s hrs, mul_zero]
      · have h0 : Lmat s r = 0 := by simp only [Lmat, Matrix.of_apply, hrs, ↓reduceIte, hne.symm]
        rw [h0, zero_mul]
    rw [hdiag, one_mul, hrest, add_zero] at hmul
    exact hmul
  have hut : U.IsUpperTriangular := by
    intro s' t' hst'
    have hlt : t'.val < s'.val := hst'
    simp only [U, Matrix.of_apply]
    rw [hLinv_lt ⟨q - 1 - s'.val, by omega⟩ ⟨q - 1 - t'.val, by omega⟩ (by dsimp; omega), mul_zero]
  have hdiag : ∀ s' : Fin q, U s' s' = (Real.sqrt (gsSq (rowToCol R) (a + (q - 1 - s'.val))))⁻¹ := fun s' => by
    simp only [U, Matrix.of_apply, hLinv_diag, mul_one]
  refine ⟨hut,
    fun s' => by rw [hdiag s']; exact inv_pos.mpr (Real.sqrt_pos.mpr (hgs_pos ⟨q - 1 - s'.val, by omega⟩)),
    fun s' => by rw [hdiag s', inv_pow, Real.sq_sqrt (hgs_pos ⟨q - 1 - s'.val, by omega⟩).le],
    by rw [Matrix.det_of_isUpperTriangular hut]; exact Finset.prod_congr rfl fun s' _ => hdiag s',
    ?_, ?_⟩
  · intro v z
    let u0 : Nat → ℝ := fun r => (z (q - 1 - r) : ℝ)
    let uF : Fin q → ℝ := fun r => u0 r.val
    have hmul_eq : ∀ s : Fin q, (Lmat⁻¹ *ᵥ uF) s = fwdSub L u0 s.val := by
      have hLmul : Lmat *ᵥ (fun s : Fin q => fwdSub L u0 s.val) = uF := by
        funext s
        rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
        have hdiagL : Lmat s s = 1 := by simp only [Lmat, Matrix.of_apply, lt_irrefl, ↓reduceIte]
        rw [hdiagL, one_mul]
        have hrest : ∑ t ∈ Finset.univ.erase s, Lmat s t * fwdSub L u0 t.val =
            ∑ t ∈ Finset.range s.val, L s.val t * fwdSub L u0 t := by
          refine Finset.sum_bij_ne_zero (fun t _ _ => t.val)
            (fun t ht hnz => by
              have hne : t ≠ s := (Finset.mem_erase.mp ht).1
              by_cases hlt : t.val < s.val
              · exact Finset.mem_range.mpr hlt
              · exfalso; apply hnz; simp only [Lmat, Matrix.of_apply, hlt, ↓reduceIte, hne.symm, zero_mul])
            (fun t1 _ _ t2 _ _ h => Fin.ext h)
            (fun t ht hnz => ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
              Finset.mem_erase.mpr ⟨fun h => by have h' := congrArg Fin.val h; dsimp at h'; have := Finset.mem_range.mp ht; omega,
                Finset.mem_univ _⟩,
              fun h0 => by
                have hlt : t < s.val := Finset.mem_range.mp ht
                simp only [Lmat, Matrix.of_apply, hlt, ↓reduceIte] at h0; exact hnz h0, rfl⟩)
            (fun t ht hnz => by
              have hne : t ≠ s := (Finset.mem_erase.mp ht).1
              have hlt : t.val < s.val := by
                by_contra h; apply hnz; simp only [Lmat, Matrix.of_apply, h, ↓reduceIte, hne.symm, zero_mul]
              simp only [Lmat, Matrix.of_apply, hlt, ↓reduceIte])
        rw [hrest]; exact fwdSub_spec L u0 s.val
      intro s
      have h := congrFun (congrArg (fun w => Lmat⁻¹ *ᵥ w) hLmul) s
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Lmat hLunit, Matrix.one_mulVec] at h
      exact h.symm
    have hnorm := dualVecOfU_normSq haq hdet u0
    rw [hnorm]
    have hU_mul : ∀ s' : Fin q,
        (∑ t' ∈ Finset.Ici s', U s' t' * (v t' : ℝ)) =
          (Real.sqrt (gsSq (rowToCol R) (a + (q - 1 - s'.val))))⁻¹ *
            fwdSub L u0 (q - 1 - s'.val) := fun s' => by
      have hfull : ∑ t' ∈ Finset.Ici s', U s' t' * (v t' : ℝ) = ∑ t' : Fin q, U s' t' * (v t' : ℝ) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici s'))]
        intro t' _ hnot; have hlt : t' < s' := not_le.mp (fun h => hnot (Finset.mem_Ici.mpr h)); rw [hut hlt, zero_mul]
      rw [hfull]
      simp only [U, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [← hmul_eq ⟨q - 1 - s'.val, by omega⟩, Matrix.mulVec, dotProduct]
      refine Finset.sum_bij (fun t' _ => ⟨q - 1 - t'.val, by omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun t1 _ t2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun r _ => ⟨⟨q - 1 - r.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun t' _ => by
          simp only [uF, u0, z, show q - 1 - (q - 1 - t'.val) = t'.val by omega, t'.isLt, dite_true, Fin.eta])
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_bij (fun s' _ => ⟨q - 1 - s'.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun s1 _ s2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun s _ => ⟨⟨q - 1 - s.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun s' _ => by
        rw [hU_mul s', mul_pow, inv_pow, Real.sq_sqrt (hgs_pos ⟨q - 1 - s'.val, by omega⟩).le, div_eq_inv_mul])
  · intro v
    refine Finset.sum_congr rfl fun s' _ => ?_
    congr 1
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ (Finset.Ici s'))]
    intro t' _ hnot
    have hlt : t' < s' := not_le.mp (fun h => hnot (Finset.mem_Ici.mpr h))
    rw [hut hlt, zero_mul]

/-- **Primal Blichfeldt Existence (`1 ≤ q ≤ 32`):** works for `q = 16` (`S8` inner DBKZ) and small `k`! -/
theorem exists_short_primal_blichfeldt {k a q : Nat} {R : Fin k → Fin k → Int}
    (hq1 : 1 ≤ q) (haq : a + q ≤ k) (hdet : (Matrix.of R).det ≠ 0) :
    ∃ y : Nat → Int,
      (∃ t < q, y t ≠ 0) ∧
      (fpProjQForm R a q haq y : ℝ) ≤ gsSq (rowToCol R) a ∧
      (fpProjQForm R a q haq y : ℝ) ≤
        ((2 / Real.pi) * (Real.Gamma ((q : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (q : ℝ))) *
          (∏ j ∈ Finset.range q, gsSq (rowToCol R) (a + j)) ^ ((1 : ℝ) / (q : ℝ)) := by
  obtain ⟨hut, hdiag_pos, hdiag_sq, hUdet, hform, hmv⟩ := primal_ut_matrix_eq haq hdet
  set U : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun i j =>
    if i.val < j.val then Real.sqrt (gsSq (rowToCol R) (a + i.val)) * (gsMuQ R (a + j.val) (a + i.val) (by omega) (by omega) : ℝ)
    else if i = j then Real.sqrt (gsSq (rowToCol R) (a + i.val)) else 0
  have hUdet_pos : 0 < U.det := by
    rw [hUdet]; exact Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (by
      rw [gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]; exact_mod_cast (bStar_props R hdet (a + i.val) (by omega)).2.1)
  obtain ⟨v, hv_ne, hv_le⟩ := blichfeldt_svp_sq hq1 U hUdet_pos.ne'
  rw [hmv v, hform v, abs_of_pos hUdet_pos] at hv_le
  have hprod_eq : U.det ^ ((2 : ℝ) / (q : ℝ)) =
      (∏ j ∈ Finset.range q, gsSq (rowToCol R) (a + j)) ^ ((1 : ℝ) / (q : ℝ)) := by
    have hsq : U.det ^ 2 = ∏ j ∈ Finset.range q, gsSq (rowToCol R) (a + j) := by
      rw [hUdet, ← Finset.prod_pow, ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun i _ => Real.sq_sqrt (by
        rw [gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]; exact_mod_cast (bStar_props R hdet (a + i.val) (by omega)).2.1.le)
    rw [← hsq, show (U.det ^ 2 : ℝ) = U.det ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_mul hUdet_pos.le]; congr 1; ring
  rw [hprod_eq] at hv_le
  let y : Nat → Int := fun t => if ht : t < q then v ⟨t, ht⟩ else 0
  have hy_nz : ∃ t < q, y t ≠ 0 := by
    have hne : ∃ i : Fin q, v i ≠ 0 := Function.ne_iff.mp hv_ne
    obtain ⟨i, hi⟩ := hne
    exact ⟨i.val, i.isLt, by simp only [y, i.isLt, dite_true, Fin.eta]; exact hi⟩
  by_cases hle : (fpProjQForm R a q haq y : ℝ) ≤ gsSq (rowToCol R) a
  · exact ⟨y, hy_nz, hle, hv_le⟩
  · let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
    have he0 : (fpProjQForm R a q haq e0 : ℝ) = gsSq (rowToCol R) a := by
      have h1 : fpProjQForm R a q haq e0 = gsSqQ R a (by omega) := by
        unfold fpProjQForm
        rw [Finset.sum_eq_single 0]
        · rw [dite_eq_left (by omega : 0 < q)]
          have hz : ∑ x ∈ Finset.Ico (0 + 1) q, (if h : x < q then (e0 x : ℚ) * gsMuQ R (a + x) (a + 0) (by omega) (by omega) else 0) = 0 :=
            Finset.sum_eq_zero fun t ht => by
              have h1 := (Finset.mem_Ico.mp ht).1
              split_ifs <;> simp only [e0, show t ≠ 0 by omega, ↓reduceIte, Int.cast_zero, zero_mul]
          rw [hz]; simp only [e0, ↓reduceIte, Int.cast_one, add_zero, one_pow, mul_one, Nat.add_zero]
        · intro r hr hne
          have hr' := Finset.mem_range.mp hr
          rw [dite_eq_left hr']
          have hz : ∑ x ∈ Finset.Ico (r + 1) q, (if h : x < q then (e0 x : ℚ) * gsMuQ R (a + x) (a + r) (by omega) (by omega) else 0) = 0 :=
            Finset.sum_eq_zero fun t ht => by
              have h1 := (Finset.mem_Ico.mp ht).1
              split_ifs <;> simp only [e0, show t ≠ 0 by omega, ↓reduceIte, Int.cast_zero, zero_mul]
          rw [hz]; simp only [e0, hne, ↓reduceIte, Int.cast_zero, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [h1, ← gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
    exact ⟨e0, ⟨0, by omega, by decide⟩, he0.le, by linarith⟩

/-- **Dual Blichfeldt Existence (`1 ≤ q ≤ 32`):** works for `q = 16` (`S8` inner DBKZ)! -/
theorem exists_short_dual_blichfeldt {k a q : Nat} {R : Fin k → Fin k → Int}
    (hq1 : 1 ≤ q) (haq : a + q ≤ k) (hdet : (Matrix.of R).det ≠ 0) :
    ∃ z : Nat → Int,
      (∃ t < q, z t ≠ 0) ∧
      ∑ c : Fin k, dualVecOfU R a q haq (fun r => (z (q - 1 - r) : ℝ)) c ^ 2 ≤
        ((2 / Real.pi) * (Real.Gamma ((q : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (q : ℝ))) *
          (∏ j ∈ Finset.range q, gsSq (rowToCol R) (a + j))⁻¹ ^ ((1 : ℝ) / (q : ℝ)) := by
  obtain ⟨U, hut, hdiag_pos, hdiag_sq, hUdet, hform, hmv⟩ := dual_ut_matrix_eq haq hdet
  have hUdet_pos : 0 < U.det := by
    rw [hUdet]; exact Finset.prod_pos fun s' _ => inv_pos.mpr (Real.sqrt_pos.mpr (by
      rw [gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]; exact_mod_cast (bStar_props R hdet (a + (q - 1 - s'.val)) (by omega)).2.1))
  obtain ⟨v, hv_ne, hv_le⟩ := blichfeldt_svp_sq hq1 U hUdet_pos.ne'
  rw [hmv v, hform v, abs_of_pos hUdet_pos] at hv_le
  have hprod_eq : U.det ^ ((2 : ℝ) / (q : ℝ)) =
      (∏ j ∈ Finset.range q, gsSq (rowToCol R) (a + j))⁻¹ ^ ((1 : ℝ) / (q : ℝ)) := by
    have hsq : U.det ^ 2 = (∏ j ∈ Finset.range q, gsSq (rowToCol R) (a + j))⁻¹ := by
      rw [hUdet, ← Finset.prod_pow, ← Fin.prod_univ_eq_prod_range, ← Finset.prod_inv_distrib]
      refine Finset.prod_bij (fun s' _ => ⟨q - 1 - s'.val, by omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun s1 _ s2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun r _ => ⟨⟨q - 1 - r.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
        (fun s' _ => by
          rw [inv_pow, Real.sq_sqrt (by
            rw [gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]; exact_mod_cast (bStar_props R hdet (a + (q - 1 - s'.val)) (by omega)).2.1.le)])
    rw [← hsq, show (U.det ^ 2 : ℝ) = U.det ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_mul hUdet_pos.le]; congr 1; ring
  rw [hprod_eq] at hv_le
  let z : Nat → Int := fun t => if ht : t < q then v ⟨t, ht⟩ else 0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
  exact ⟨z, ⟨i.val, i.isLt, by simp only [z, i.isLt, dite_true, Fin.eta]; exact hi⟩, hv_le⟩

/-- **Primal `dim-28` Cohn–Elkies Existence** (directly from `CohnElkiesData28.ceBound_28`!). -/
theorem exists_short_primal_ce28 {k a : Nat} {R : Fin k → Fin k → Int}
    (ha28 : a + 28 ≤ k) (hdet : (Matrix.of R).det ≠ 0) :
    ∃ y : Nat → Int,
      (∃ t < 28, y t ≠ 0) ∧
      (fpProjQForm R a 28 ha28 y : ℝ) ≤ gsSq (rowToCol R) a ∧
      (fpProjQForm R a 28 ha28 y : ℝ) ≤
        ((448924 : ℝ) / 100000) * (∏ j ∈ Finset.range 28, gsSq (rowToCol R) (a + j)) ^ ((1 : ℝ) / 28) := by
  obtain ⟨hut, hdiag_pos, hdiag_sq, _, hform, _⟩ := primal_ut_matrix_eq ha28 hdet
  set U : Matrix (Fin 28) (Fin 28) ℝ := Matrix.of fun i j =>
    if i.val < j.val then Real.sqrt (gsSq (rowToCol R) (a + i.val)) * (gsMuQ R (a + j.val) (a + i.val) (by omega) (by omega) : ℝ)
    else if i = j then Real.sqrt (gsSq (rowToCol R) (a + i.val)) else 0
  obtain ⟨v, hv_ne, hv_le⟩ := ceBound_28 U hut hdiag_pos
  rw [hform v] at hv_le
  have hprod : (∏ i : Fin 28, U i i ^ 2) = ∏ j ∈ Finset.range 28, gsSq (rowToCol R) (a + j) := by
    rw [← Fin.prod_univ_eq_prod_range]; exact Finset.prod_congr rfl fun i _ => hdiag_sq i
  rw [hprod] at hv_le
  let y : Nat → Int := fun t => if ht : t < 28 then v ⟨t, ht⟩ else 0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
  by_cases hle : (fpProjQForm R a 28 ha28 y : ℝ) ≤ gsSq (rowToCol R) a
  · exact ⟨y, ⟨i.val, i.isLt, by simp only [y, i.isLt, dite_true, Fin.eta]; exact hi⟩, hle, hv_le⟩
  · let e0 : Nat → Int := fun t => if t = 0 then 1 else 0
    have he0 : (fpProjQForm R a 28 ha28 e0 : ℝ) = gsSq (rowToCol R) a := by
      have h1 : fpProjQForm R a 28 ha28 e0 = gsSqQ R a (by omega) := by
        unfold fpProjQForm; rw [Finset.sum_eq_single 0]
        · rw [dite_eq_left (by decide)]
          have hz : ∑ x ∈ Finset.Ico (0 + 1) 28, (if h : x < 28 then (e0 x : ℚ) * gsMuQ R (a + x) (a + 0) (by omega) (by omega) else 0) = 0 :=
            Finset.sum_eq_zero fun t ht => by have := (Finset.mem_Ico.mp ht).1; split_ifs <;> simp only [e0, show t ≠ 0 by omega, ↓reduceIte, Int.cast_zero, zero_mul]
          rw [hz]; simp only [e0, ↓reduceIte, Int.cast_one, add_zero, one_pow, mul_one, Nat.add_zero]
        · intro r hr hne
          have hr' := Finset.mem_range.mp hr
          rw [dite_eq_left hr']
          have hz : ∑ x ∈ Finset.Ico (r + 1) 28, (if h : x < 28 then (e0 x : ℚ) * gsMuQ R (a + x) (a + r) (by omega) (by omega) else 0) = 0 :=
            Finset.sum_eq_zero fun t ht => by have := (Finset.mem_Ico.mp ht).1; split_ifs <;> simp only [e0, show t ≠ 0 by omega, ↓reduceIte, Int.cast_zero, zero_mul]
          rw [hz]; simp only [e0, hne, ↓reduceIte, Int.cast_zero, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by decide)) h
      rw [h1, ← gsSq_rowToCol_eq_gsSqQ R hdet (by omega)]
    exact ⟨e0, ⟨0, by decide, by decide⟩, he0.le, by linarith⟩

/-- **Dual `dim-28` Cohn–Elkies Existence** (directly from `CohnElkiesData28.ceBound_28`!). -/
theorem exists_short_dual_ce28 {k a : Nat} {R : Fin k → Fin k → Int}
    (ha28 : a + 28 ≤ k) (hdet : (Matrix.of R).det ≠ 0) :
    ∃ z : Nat → Int,
      (∃ t < 28, z t ≠ 0) ∧
      ∑ c : Fin k, dualVecOfU R a 28 ha28 (fun r => (z (27 - r) : ℝ)) c ^ 2 ≤
        ((448924 : ℝ) / 100000) * (∏ j ∈ Finset.range 28, gsSq (rowToCol R) (a + j))⁻¹ ^ ((1 : ℝ) / 28) := by
  obtain ⟨U, hut, hdiag_pos, hdiag_sq, _, hform, _⟩ := dual_ut_matrix_eq ha28 hdet
  obtain ⟨v, hv_ne, hv_le⟩ := ceBound_28 U hut hdiag_pos
  rw [hform v] at hv_le
  have hprod : (∏ s' : Fin 28, U s' s' ^ 2) = (∏ j ∈ Finset.range 28, gsSq (rowToCol R) (a + j))⁻¹ := by
    rw [← Fin.prod_univ_eq_prod_range, ← Finset.prod_inv_distrib]
    refine Finset.prod_bij (fun s' _ => ⟨27 - s'.val, by omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun s1 _ s2 _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun r _ => ⟨⟨27 - r.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun s' _ => hdiag_sq s')
  rw [hprod] at hv_le
  let z : Nat → Int := fun t => if ht : t < 28 then v ⟨t, ht⟩ else 0
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
  exact ⟨z, ⟨i.val, i.isLt, by simp only [z, i.isLt, dite_true, Fin.eta]; exact hi⟩, hv_le⟩

-- =====================================================================
-- Section 3: Parameterized Primal & Dual `BlockStep` Constructors
-- =====================================================================

/-- Helper: `gsSq (rowToCol R') a ≤ fpProjQForm R a q haq bestX` after `fpEuclidPrimal`! -/
theorem gsSq_le_fpProjQForm_of_primal_euclid_gen {k a q : Nat} {R R' : Fin k → Fin k → Int}
    {bestX : Nat → Int} {g : Int} (hq : 1 ≤ q) (haq : a + q ≤ k) (hdet : (Matrix.of R).det ≠ 0)
    (hblk : SameRowBlock a q R R') (hgnz : g ≠ 0)
    (hcomb : ∀ c : Fin k, g * R' ⟨a, by omega⟩ c =
      ∑ t ∈ Finset.range q, if ht : t < q then bestX t * R ⟨a + t, by omega⟩ c else 0) :
    gsSq (rowToCol R') a ≤ (fpProjQForm R a q haq bestX : ℝ) := by
  have hR_det : (rowToCol R).det ≠ 0 := by unfold rowToCol; rw [Matrix.det_transpose]; exact hdet
  obtain ⟨U, hU, hEq⟩ := hblk.exists_blockUnimodular hR_det
  have hR'_det : (rowToCol R').det ≠ 0 := by rw [hEq]; exact SameLattice.det_ne_zero ⟨U, hU.unimodular, rfl⟩ hR_det
  have hR'_mat_det : (Matrix.of R').det ≠ 0 := by rw [← Matrix.det_transpose]; exact hR'_det
  -- `g * b'_a = ∑ bestX_t * b_{a+t}`, and `b'_0..b'_{a-1} = b_0..b_{a-1}`, so projecting orthogonal to
  -- `span(b_0..b_{a-1})` gives `g^2 * gsSq(R', a) = fpProjQForm(R, a, q, bestX)`, and `g^2 ≥ 1`!
  have hgs_eq : (g : ℝ) ^ 2 * gsSq (rowToCol R') a = (fpProjQForm R a q haq bestX : ℝ) := by
    have hpref : ∀ j (hj : j < a), R' ⟨j, by omega⟩ = R ⟨j, by omega⟩ := fun j hj => hblk.fixLeft ⟨j, by omega⟩ hj
    have hcomb_q : ∀ c : Fin k, ((g : ℚ) * (R' ⟨a, by omega⟩ c : ℚ)) =
        ∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) * (R ⟨a + t, by omega⟩ c : ℚ) else 0 := fun c => by
      have h := congrArg (Int.cast (R := ℚ)) (hcomb c)
      rw [Int.cast_mul, Int.cast_sum] at h
      refine h.trans (Finset.sum_congr rfl fun t _ => by split_ifs <;> simp only [Int.cast_mul, Int.cast_zero])
    have hbStar_eq : ∀ j (hj : j < a), bStar R' j (by omega) = bStar R j (by omega) := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ih =>
        intro hj
        funext c
        have h1 := row_eq_bStar_sum R' (by omega : j < k) c
        have h2 := row_eq_bStar_sum R (by omega : j < k) c
        rw [congrFun (hpref j hj) c] at h1
        have hsum : ∑ l : Fin j, gsMuQ R' j l.val (by omega) (by omega) * bStar R' l.val (by omega) c =
            ∑ l : Fin j, gsMuQ R j l.val (by omega) (by omega) * bStar R l.val (by omega) c := by
          refine Finset.sum_congr rfl fun l _ => ?_
          have hl : l.val < j := l.isLt
          have hbs := ih l.val hl (by omega)
          have hmu_eq : gsMuQ R' j l.val (by omega) (by omega) = gsMuQ R j l.val (by omega) (by omega) := by
            unfold gsMuQ; rw [hbs, hpref j hj]
          rw [hmu_eq, hbs]
        linarith
    have hproj_eq : ∀ c : Fin k, (g : ℚ) * bStar R' a (by omega) c =
        ∑ r ∈ Finset.range q, if hr : r < q then
          ((bestX r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then gsMuQ R (a + t) (a + r) (by omega) (by omega) * (bestX t : ℚ) else 0) *
          bStar R (a + r) (by omega) c else 0 := by
      -- Both sides equal `g * R'_a - proj_{0..a-1}(g * R'_a)` since `bStar R (a+r)` are orthogonal to `0..a-1`!
      have hfull_c : ∀ c : Fin k, (g : ℚ) * (R' ⟨a, by omega⟩ c : ℚ) =
          (∑ l : Fin a, (g : ℚ) * gsMuQ R' a l.val (by omega) (by omega) * bStar R l.val (by omega) c) +
          (g : ℚ) * bStar R' a (by omega) c := fun c => by
        have hc := row_eq_bStar_sum R' (by omega : a < k) c
        have hsum : ∑ l : Fin a, gsMuQ R' a l.val (by omega) (by omega) * bStar R' l.val (by omega) c =
            ∑ l : Fin a, gsMuQ R' a l.val (by omega) (by omega) * bStar R l.val (by omega) c :=
          Finset.sum_congr rfl fun l _ => by rw [hbStar_eq l.val l.isLt]
        rw [hsum] at hc
        calc (g : ℚ) * (R' ⟨a, by omega⟩ c : ℚ)
            = (g : ℚ) * (bStar R' a (by omega) c + ∑ l : Fin a, gsMuQ R' a l.val (by omega) (by omega) * bStar R l.val (by omega) c) := by rw [hc]
          _ = _ := by rw [mul_add, Finset.mul_sum]; ring_nf
      have hdot_orth : ∀ l : Fin a,
          ∑ c : Fin k, bStar R l.val (by omega) c * ((g : ℚ) * bStar R' a (by omega) c) = 0 := fun l => by
        rw [show (∑ c : Fin k, bStar R l.val (by omega) c * ((g : ℚ) * bStar R' a (by omega) c)) =
            (g : ℚ) * ∑ c : Fin k, bStar R' a (by omega) c * bStar R' l.val (by omega) c from by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by rw [hbStar_eq l.val l.isLt]; ring]
        have := (bStar_props R' hR'_mat_det a (by omega)).1 l.val l.isLt
        unfold gsDot at this; rw [this, mul_zero]
      -- Compute inner product of `hcomb_q` against `bStar R l` (`l < a`) to show projections match!
      have hcoeff_eq : ∀ l : Fin a, (g : ℚ) * gsMuQ R' a l.val (by omega) (by omega) =
          ∑ t ∈ Finset.range q, if ht : t < q then gsMuQ R (a + t) l.val (by omega) (by omega) * (bestX t : ℚ) else 0 := fun l => by
        have h1 : ∑ c : Fin k, bStar R l.val (by omega) c * ((g : ℚ) * (R' ⟨a, by omega⟩ c : ℚ)) =
            ((g : ℚ) * gsMuQ R' a l.val (by omega) (by omega)) * gsSqQ R l.val (by omega) := by
          have hrew : ∀ c, bStar R l.val (by omega) c * ((g : ℚ) * (R' ⟨a, by omega⟩ c : ℚ)) =
              (g : ℚ) * (bStar R' l.val (by omega) c * (R' ⟨a, by omega⟩ c : ℚ)) := fun c => by rw [hbStar_eq l.val l.isLt]; ring
          simp only [hrew, ← Finset.mul_sum]
          have hmu_def : gsMuQ R' a l.val (by omega) (by omega) * gsSqQ R' l.val (by omega) =
              ∑ c : Fin k, (R' ⟨a, by omega⟩ c : ℚ) * bStar R' l.val (by omega) c := by
            unfold gsMuQ; exact div_mul_cancel₀ _ (bStar_props R' hR'_mat_det l.val (by omega)).2.1.ne'
          have hgs_eq_l : gsSqQ R' l.val (by omega) = gsSqQ R l.val (by omega) := by unfold gsSqQ; rw [hbStar_eq l.val l.isLt]
          rw [← hgs_eq_l, mul_assoc, hmu_def]; congr 1; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
        have h2 : ∑ c : Fin k, bStar R l.val (by omega) c * ((g : ℚ) * (R' ⟨a, by omega⟩ c : ℚ)) =
            (∑ t ∈ Finset.range q, if ht : t < q then gsMuQ R (a + t) l.val (by omega) (by omega) * (bestX t : ℚ) else 0) *
              gsSqQ R l.val (by omega) := by
          simp only [hcomb_q, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t ht => ?_
          have ht' := Finset.mem_range.mp ht
          simp only [ht', dite_true]
          have hmu_def : gsMuQ R (a + t) l.val (by omega) (by omega) * gsSqQ R l.val (by omega) =
              ∑ c : Fin k, (R ⟨a + t, by omega⟩ c : ℚ) * bStar R l.val (by omega) c := by
            unfold gsMuQ; exact div_mul_cancel₀ _ (bStar_props R hdet l.val (by omega)).2.1.ne'
          calc ∑ c : Fin k, bStar R l.val (by omega) c * ((bestX t : ℚ) * (R ⟨a + t, by omega⟩ c : ℚ))
              = (bestX t : ℚ) * ∑ c : Fin k, (R ⟨a + t, by omega⟩ c : ℚ) * bStar R l.val (by omega) c := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
            _ = (bestX t : ℚ) * (gsMuQ R (a + t) l.val (by omega) (by omega) * gsSqQ R l.val (by omega)) := by rw [hmu_def]
            _ = _ := by ring
        have hpos := (bStar_props R hdet l.val (by omega)).2.1.ne'
        exact mul_right_cancel₀ hpos (h1.symm.trans h2)
      -- Subtracting the `< a` projection from `hcomb_q` yields the exact orthogonal expansion!
      intro c
      have hr_exp : ∀ t, (ht : t < q) → (R ⟨a + t, by omega⟩ c : ℚ) =
          (∑ l : Fin a, gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c) +
          (∑ r ∈ Finset.range t, if hr : r < q then gsMuQ R (a + t) (a + r) (by omega) (by omega) * bStar R (a + r) (by omega) c else 0) +
          bStar R (a + t) (by omega) c := fun t ht => by
        have h := row_eq_bStar_sum R (by omega : a + t < k) c
        have hsplit : ∑ l : Fin (a + t), gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c =
            (∑ l : Fin a, gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c) +
            (∑ r ∈ Finset.range t, if hr : r < q then gsMuQ R (a + t) (a + r) (by omega) (by omega) * bStar R (a + r) (by omega) c else 0) := by
          have h0 : ∑ l : Fin (a + t), gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c =
              ∑ l : Fin (a + t), if hl : l.val < a + t then gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c else 0 :=
            Finset.sum_congr rfl fun l _ => by rw [dite_eq_left l.isLt]
          rw [h0, Fin.sum_univ_eq_sum_range (fun l => if hl : l < a + t then gsMuQ R (a + t) l (by omega) (by omega) * bStar R l (by omega) c else 0),
              Finset.sum_range_add]
          congr 1
          · rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun l _ => by rw [dite_eq_left (by omega)]
          · refine Finset.sum_congr rfl fun r hr => by
              have hr' := Finset.mem_range.mp hr
              rw [dite_eq_left (by omega), dite_eq_left (by omega)]
        linarith
      have hsub := hcomb_q c
      rw [hfull_c c] at hsub
      have h1 : (∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) * (R ⟨a + t, by omega⟩ c : ℚ) else 0) =
          (∑ l : Fin a, (g : ℚ) * gsMuQ R' a l.val (by omega) (by omega) * bStar R l.val (by omega) c) +
          (∑ r ∈ Finset.range q, if hr : r < q then
            ((bestX r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
              if ht : t < q then gsMuQ R (a + t) (a + r) (by omega) (by omega) * (bestX t : ℚ) else 0) *
            bStar R (a + r) (by omega) c else 0) := by
        have hstep1 : (∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) * (R ⟨a + t, by omega⟩ c : ℚ) else 0) =
            (∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) *
              (∑ l : Fin a, gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c) else 0) +
            (∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) *
              (∑ r ∈ Finset.range t, if hr : r < q then gsMuQ R (a + t) (a + r) (by omega) (by omega) * bStar R (a + r) (by omega) c else 0) else 0) +
            (∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) * bStar R (a + t) (by omega) c else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t ht => ?_
          have ht' := Finset.mem_range.mp ht
          rw [dite_eq_left ht', dite_eq_left ht', dite_eq_left ht', dite_eq_left ht', hr_exp t ht']; ring
        rw [hstep1]
        have hpart1 : (∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) *
            (∑ l : Fin a, gsMuQ R (a + t) l.val (by omega) (by omega) * bStar R l.val (by omega) c) else 0) =
            ∑ l : Fin a, (g : ℚ) * gsMuQ R' a l.val (by omega) (by omega) * bStar R l.val (by omega) c := by
          trans (∑ t ∈ Finset.range q, ∑ l : Fin a,
            (if ht : t < q then gsMuQ R (a + t) l.val (by omega) (by omega) * (bestX t : ℚ) else 0) * bStar R l.val (by omega) c)
          · refine Finset.sum_congr rfl fun t ht => by
              have ht' := Finset.mem_range.mp ht; rw [dite_eq_left ht', Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ => by rw [dite_eq_left ht']; ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => by rw [← Finset.sum_mul, ← hcoeff_eq l]
        have hpart2 : (∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) *
              (∑ r ∈ Finset.range t, if hr : r < q then gsMuQ R (a + t) (a + r) (by omega) (by omega) * bStar R (a + r) (by omega) c else 0) else 0) +
            (∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) * bStar R (a + t) (by omega) c else 0) =
            ∑ r ∈ Finset.range q, if hr : r < q then
              ((bestX r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
                if ht : t < q then gsMuQ R (a + t) (a + r) (by omega) (by omega) * (bestX t : ℚ) else 0) *
              bStar R (a + r) (by omega) c else 0 := by
          have hswap : (∑ t ∈ Finset.range q, if ht : t < q then (bestX t : ℚ) *
                (∑ r ∈ Finset.range t, if hr : r < q then gsMuQ R (a + t) (a + r) (by omega) (by omega) * bStar R (a + r) (by omega) c else 0) else 0) =
              ∑ r ∈ Finset.range q, if hr : r < q then
                (∑ t ∈ Finset.Ico (r + 1) q,
                  if ht : t < q then gsMuQ R (a + t) (a + r) (by omega) (by omega) * (bestX t : ℚ) else 0) *
                bStar R (a + r) (by omega) c else 0 := by
            trans (∑ t ∈ Finset.range q, ∑ r ∈ Finset.range q,
              if hrt : r < t ∧ t < q then (bestX t : ℚ) * (gsMuQ R (a + t) (a + r) (by omega) (by omega) * bStar R (a + r) (by omega) c) else 0)
            · refine Finset.sum_congr rfl fun t ht => ?_
              have ht' := Finset.mem_range.mp ht
              rw [dite_eq_left ht', Finset.mul_sum, ← Finset.sum_subset (Finset.range_mono (le_of_lt ht'))]
              · refine Finset.sum_congr rfl fun r hr => by
                  have hr' := Finset.mem_range.mp hr
                  rw [dite_eq_left (by omega : r < q), dite_eq_left ⟨hr', ht'⟩]
              · intro r _ hnot; rw [dite_eq_right (fun h => hnot (Finset.mem_range.mpr h.1))]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r hr => ?_
              have hr' := Finset.mem_range.mp hr
              rw [dite_eq_left hr', Finset.sum_mul, ← Finset.sum_subset (show Finset.Ico (r + 1) q ⊆ Finset.range q from fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)]
              · refine Finset.sum_congr rfl fun t ht => by
                  have h1 := (Finset.mem_Ico.mp ht).1; have h2 := (Finset.mem_Ico.mp ht).2
                  rw [dite_eq_left ⟨by omega, h2⟩, dite_eq_left h2]; ring
              · intro t ht hnot
                have ht' := Finset.mem_range.mp ht
                rw [dite_eq_right (fun h => hnot (Finset.mem_Ico.mpr ⟨by omega, ht'⟩))]
          rw [hswap, add_comm, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r hr => by
            have hr' := Finset.mem_range.mp hr
            rw [dite_eq_left hr', dite_eq_left hr', dite_eq_left hr']; ring
        rw [hpart1, add_assoc, hpart2]
      linarith
    -- Now square both sides and sum over `c : Fin k` using mutual orthogonality of `bStar R (a+r)`!
    have hsq_q : (g : ℚ) ^ 2 * gsSqQ R' a (by omega) = fpProjQForm R a q haq bestX := by
      have hlhs : (g : ℚ) ^ 2 * gsSqQ R' a (by omega) =
          ∑ c : Fin k, ((g : ℚ) * bStar R' a (by omega) c) ^ 2 := by
        unfold gsSqQ gsDot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      rw [hlhs]
      simp only [hproj_eq]
      let coeff : Nat → ℚ := fun r =>
        if hr : r < q then (bestX r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then gsMuQ R (a + t) (a + r) (by omega) (by omega) * (bestX t : ℚ) else 0 else 0
      have hsq_sum : ∑ c : Fin k, (∑ r ∈ Finset.range q, if hr : r < q then coeff r * bStar R (a + r) (by omega) c else 0) ^ 2 =
          ∑ r ∈ Finset.range q, if hr : r < q then coeff r ^ 2 * gsSqQ R (a + r) (by omega) else 0 := by
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r1 hr1 => ?_
        rw [Finset.sum_comm]
        have hr1' := Finset.mem_range.mp hr1
        rw [Finset.sum_eq_single r1]
        · simp only [hr1', dite_true]
          unfold gsSqQ gsDot; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
        · intro r2 hr2 hne
          have hr2' := Finset.mem_range.mp hr2
          have hrew : (∑ c : Fin k, (if hr : r2 < q then coeff r2 * bStar R (a + r2) (by omega) c else 0) *
              (if hr : r1 < q then coeff r1 * bStar R (a + r1) (by omega) c else 0)) =
              (coeff r1 * coeff r2) * ∑ c : Fin k, bStar R (a + r1) (by omega) c * bStar R (a + r2) (by omega) c := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by
              simp only [hr1', hr2', dite_true]; ring
          rw [hrew]
          have horth : ∑ c : Fin k, bStar R (a + r1) (by omega) c * bStar R (a + r2) (by omega) c = 0 := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact (bStar_props R hdet (a + r1) (by omega)).1 (a + r2) (by omega)
            · have := (bStar_props R hdet (a + r2) (by omega)).1 (a + r1) (by omega)
              unfold gsDot at this; rw [← this]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _
          rw [horth, mul_zero]
        · intro h; exact absurd hr1 h
      have hterm_eq : ∀ c : Fin k,
          (∑ r ∈ Finset.range q, if hr : r < q then
            ((bestX r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
              if ht : t < q then gsMuQ R (a + t) (a + r) (by omega) (by omega) * (bestX t : ℚ) else 0) *
            bStar R (a + r) (by omega) c else 0) =
          ∑ r ∈ Finset.range q, if hr : r < q then coeff r * bStar R (a + r) (by omega) c else 0 := fun c =>
        Finset.sum_congr rfl fun r hr => by have hr' := Finset.mem_range.mp hr; simp only [coeff, hr', dite_true]
      simp only [hterm_eq, hsq_sum]
      unfold fpProjQForm
      refine Finset.sum_congr rfl fun r hr => by
        have hr' := Finset.mem_range.mp hr
        simp only [coeff, hr', dite_true]
        rw [mul_comm]; congr 1; apply congrArg (· ^ 2); congr 1
        exact Finset.sum_congr rfl fun t _ => by split_ifs <;> simp only [mul_comm]
    rw [gsSq_rowToCol_eq_gsSqQ R' hR'_mat_det (by omega)]
    exact_mod_cast hsq_q
  have hg2 : (1 : ℝ) ≤ (g : ℝ) ^ 2 := by
    have : (1 : Int) ≤ g * g := by
      rcases lt_or_gt_of_ne hgnz with hlt | hgt <;> nlinarith
    have h1 : (1 : ℝ) ≤ ((g * g : Int) : ℝ) := by exact_mod_cast this
    push_cast at h1; linarith [sq (g : ℝ)]
  nlinarith [gsSq_pos hR'_det a]

/-- **Unified Parameterized Primal `BlockStep` (`q ∈ {16, 28}` or any `2 ≤ q ≤ 28`):** -/
theorem primal_blockStep_gen {k a q : Nat} {R R' : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {bestX : Nat → Int} {g : Int} {H η : ℝ}
    (hq2 : 2 ≤ q) (haq : a + q ≤ k) (hdet : (Matrix.of R).det ≠ 0)
    (hH_pos : 0 < H) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hex : ∃ y : Nat → Int, (∃ t < q, y t ≠ 0) ∧
      (fpProjQForm R a q haq y : ℝ) ≤ gsSq (rowToCol R) a ∧
      (fpProjQForm R a q haq y : ℝ) ≤ H ^ 2 * (∏ j ∈ Finset.range q, gsSq (rowToCol R) (a + j)) ^ ((1 : ℝ) / (q : ℝ)))
    (hblk : SameRowBlock a q R R') (hgnz : g ≠ 0)
    (hcomb : ∀ c : Fin k, g * R' ⟨a, by omega⟩ c =
      ∑ t ∈ Finset.range q, if ht : t < q then bestX t * R ⟨a + t, by omega⟩ c else 0)
    (hmin : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
      fpRho 384 MU D a q bestX ≤ fpRho 384 MU D a q y)
    (hrel_bx : (1 - η) * (fpProjQForm R a q haq bestX : ℝ) ≤ (fpRho 384 MU D a q bestX : ℝ) / (2 : ℝ) ^ 384)
    (hrel_y : ∀ y : Nat → Int, (∃ t < q, y t ≠ 0) → (fpProjQForm R a q haq y : ℝ) ≤ gsSq (rowToCol R) a →
      (fpRho 384 MU D a q y : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + η) * (fpProjQForm R a q haq y : ℝ)) :
    BlockStep (H * Real.sqrt ((1 + η) / (1 - η))) (q - 1) a (a + 1) a (a + q) (rowToCol R) (rowToCol R') := by
  have hR_det : (rowToCol R).det ≠ 0 := by unfold rowToCol; rw [Matrix.det_transpose]; exact hdet
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  have hrat_pos : 0 < (1 + η) / (1 - η) := div_pos (by linarith) h1m
  have hheff_pos : 0 < H * Real.sqrt ((1 + η) / (1 - η)) := mul_pos hH_pos (Real.sqrt_pos.mpr hrat_pos)
  obtain ⟨y, hy_nz, hy_le_a, hy_H⟩ := hex
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hminR : (fpRho 384 MU D a q bestX : ℝ) / (2 : ℝ) ^ 384 ≤ (fpRho 384 MU D a q y : ℝ) / (2 : ℝ) ^ 384 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hmin y hy_nz) h2P_pos.le
  have hgs_le_bx := gsSq_le_fpProjQForm_of_primal_euclid_gen (by omega) haq hdet hblk hgnz hcomb
  have hgs_le_y : gsSq (rowToCol R') a ≤ ((1 + η) / (1 - η)) * (fpProjQForm R a q haq y : ℝ) := by
    have h0 : (1 - η) * gsSq (rowToCol R') a ≤ (1 + η) * (fpProjQForm R a q haq y : ℝ) :=
      (mul_le_mul_of_nonneg_left hgs_le_bx h1m.le).trans (hrel_bx.trans (hminR.trans (hrel_y y hy_nz hy_le_a)))
    rw [div_mul_eq_mul_div, le_div_iff₀ h1m]; linarith
  obtain ⟨U, hU, hEq⟩ := hblk.exists_blockUnimodular hR_det
  have hR'_det : (rowToCol R').det ≠ 0 := by rw [hEq]; exact SameLattice.det_ne_zero ⟨U, hU.unimodular, rfl⟩ hR_det
  have hprod_eq : ∏ j ∈ Finset.range q, gsSq (rowToCol R') (a + j) = ∏ j ∈ Finset.range q, gsSq (rowToCol R) (a + j) := by
    rw [← vol_div_eq_prod_gsSq hR'_det a q, ← vol_div_eq_prod_gsSq hR_det a q,
        hEq, hU.vol_eq_of_ge (rowToCol R) le_rfl, hU.vol_eq_of_le (rowToCol R) le_rfl]
  have hprod_pos : 0 < ∏ j ∈ Finset.range q, gsSq (rowToCol R') (a + j) := Finset.prod_pos fun j _ => gsSq_pos hR'_det (a + j)
  have hcomb_H : gsSq (rowToCol R') a ≤ (H * Real.sqrt ((1 + η) / (1 - η))) ^ 2 *
      (∏ j ∈ Finset.range q, gsSq (rowToCol R') (a + j)) ^ ((1 : ℝ) / (q : ℝ)) := by
    rw [hprod_eq, mul_pow, Real.sq_sqrt hrat_pos.le]
    have h1 := hgs_le_y.trans (mul_le_mul_of_nonneg_left hy_H hrat_pos.le)
    linarith
  have hpow : gsSq (rowToCol R') a ^ q ≤ (H * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * q) *
      ∏ j ∈ Finset.range q, gsSq (rowToCol R') (a + j) := by
    have h1 := pow_le_pow_left₀ (gsSq_pos hR'_det a).le hcomb_H q
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hrp : ((∏ j ∈ Finset.range q, gsSq (rowToCol R') (a + j)) ^ ((1 : ℝ) / (q : ℝ))) ^ q =
        ∏ j ∈ Finset.range q, gsSq (rowToCol R') (a + j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_pos.le, one_div_mul_cancel hq_ne, Real.rpow_one]
    rw [mul_pow, ← pow_mul, hrp] at h1; exact h1
  have hstep := rowPrimalBlockStep_of_gsSq_prod (κ := q - 1) hR_det hheff_pos
    (by rwa [show q - 1 + 1 = q by omega]) (by simpa only [show q - 1 + 1 = q by omega] using hpow)
  simpa only [show q - 1 + 1 = q by omega] using hstep

/-- **Unified Parameterized Dual `BlockStep` (`q ∈ {16, 28}`):** -/
theorem dual_blockStep_gen {k a q : Nat} {R R' : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {bestX : Nat → Int} {g : Int} {H η : ℝ}
    (hq2 : 2 ≤ q) (haq : a + q ≤ k) (hdet : (Matrix.of R).det ≠ 0)
    (hH_pos : 0 < H) (hη0 : 0 ≤ η) (hη1 : η < 1)
    (hex : ∃ z : Nat → Int, (∃ t < q, z t ≠ 0) ∧
      ∑ c : Fin k, dualVecOfU R a q haq (fun r => (z (q - 1 - r) : ℝ)) c ^ 2 ≤
        H ^ 2 * (∏ j ∈ Finset.range q, gsSq (rowToCol R) (a + j))⁻¹ ^ ((1 : ℝ) / (q : ℝ)))
    (hblk : SameRowBlock a q R R') (hgnz : g ≠ 0)
    (hdot0 : ∀ r < q - 1,
      dualDot (dualVecOfU R a q haq (fun t => (bestX (q - 1 - t) : ℝ)))
        (fun row c => if h : row < k ∧ c < k then R' ⟨row, h.1⟩ ⟨c, h.2⟩ else 0) (a + r) = 0)
    (hdotL : dualDot (dualVecOfU R a q haq (fun t => (bestX (q - 1 - t) : ℝ)))
        (fun row c => if h : row < k ∧ c < k then R' ⟨row, h.1⟩ ⟨c, h.2⟩ else 0) (a + (q - 1)) = (g : ℝ))
    (hmin : ∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
      fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q bestX ≤
        fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q z)
    (hrel_bx : (1 - η) * (gsSq (rowToCol R) (a + (q - 1)) *
      ∑ c : Fin k, dualVecOfU R a q haq (fun t => (bestX (q - 1 - t) : ℝ)) c ^ 2) ≤
      (fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q bestX : ℝ) / (2 : ℝ) ^ 384)
    (hrel_z : ∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
      (fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q z : ℝ) / (2 : ℝ) ^ 384 ≤
        (1 + η) * (gsSq (rowToCol R) (a + (q - 1)) *
          ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z (q - 1 - t) : ℝ)) c ^ 2)) :
    BlockStep (H * Real.sqrt ((1 + η) / (1 - η))) (q - 1) a (a + q - 1) (a + q) a (rowToCol R) (rowToCol R') := by
  have hR_det : (rowToCol R).det ≠ 0 := by unfold rowToCol; rw [Matrix.det_transpose]; exact hdet
  obtain ⟨U, hU, hEq⟩ := hblk.exists_blockUnimodular hR_det
  have hR'_det : (rowToCol R').det ≠ 0 := by rw [hEq]; exact SameLattice.det_ne_zero ⟨U, hU.unimodular, rfl⟩ hR_det
  have hR'_mat_det : (Matrix.of R').det ≠ 0 := by rw [← Matrix.det_transpose]; exact hR'_det
  have h1m : 0 < 1 - η := sub_pos.mpr hη1
  have hrat_pos : 0 < (1 + η) / (1 - η) := div_pos (by linarith) h1m
  have hheff_pos : 0 < H * Real.sqrt ((1 + η) / (1 - η)) := mul_pos hH_pos (Real.sqrt_pos.mpr hrat_pos)
  set y := dualVecOfU R a q haq (fun t => (bestX (q - 1 - t) : ℝ))
  have hcs := one_le_dualNormSq_mul_gsSq_last (R' := R') (y := y) (g := g) haq (by omega) hR'_mat_det hgnz
    (fun j hj => by
      by_cases hja : j.val < a
      · rw [hblk.fixLeft j hja]; exact (dualVecOfU_dot_row haq hdet _).1 j hja
      · have h := hdot0 (j.val - a) (by omega); unfold dualDot at h
        rw [show a + (j.val - a) = j.val by omega] at h
        have hsum_eq : ∑ c : Fin k, y c * (R' j c : ℝ) =
            ∑ c : Fin k, y c * ((if hc : j.val < k ∧ c.val < k then R' ⟨j.val, hc.1⟩ ⟨c.val, hc.2⟩ else 0 : Int) : ℝ) :=
          Finset.sum_congr rfl fun c _ => by simp only [j.isLt, c.isLt, and_self, dite_true, Fin.eta]
        rw [hsum_eq]; exact h)
    (by
      have h := hdotL; unfold dualDot at h
      have hidx : (⟨a + q - 1, by omega⟩ : Fin k) = ⟨a + (q - 1), by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
      have hsum_eq : ∑ c : Fin k, y c * (R' ⟨a + (q - 1), by omega⟩ c : ℝ) =
          ∑ c : Fin k, y c * ((if hc : a + (q - 1) < k ∧ c.val < k then R' ⟨a + (q - 1), hc.1⟩ ⟨c.val, hc.2⟩ else 0 : Int) : ℝ) :=
        Finset.sum_congr rfl fun c _ => by simp only [show a + (q - 1) < k by omega, c.isLt, and_self, dite_true, Fin.eta]
      rw [hsum_eq]; exact h)
  rw [show a + q - 1 = a + (q - 1) by omega] at hcs
  obtain ⟨z, hz_nz, hz_H⟩ := hex
  have h2P_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hminR : (fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q bestX : ℝ) / (2 : ℝ) ^ 384 ≤
      (fpRho 384 (fpDualMU 384 q MU a) (fpDualD 384 q D a) 0 q z : ℝ) / (2 : ℝ) ^ 384 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hmin z hz_nz) h2P_pos.le
  have hy_le_z : ∑ c : Fin k, y c ^ 2 ≤
      ((1 + η) / (1 - η)) * ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z (q - 1 - t) : ℝ)) c ^ 2 := by
    have h1 := hrel_bx.trans (hminR.trans (hrel_z z hz_nz))
    have h2 : (1 - η) * ∑ c : Fin k, y c ^ 2 ≤
        (1 + η) * ∑ c : Fin k, dualVecOfU R a q haq (fun t => (z (q - 1 - t) : ℝ)) c ^ 2 :=
      le_of_mul_le_mul_left (by linarith) (gsSq_pos hR_det (a + (q - 1)))
    rw [div_mul_eq_mul_div, le_div_iff₀ h1m]; linarith
  have hprod_eq : ∏ j ∈ Finset.range q, gsSq (rowToCol R') (a + j) = ∏ j ∈ Finset.range q, gsSq (rowToCol R) (a + j) := by
    rw [← vol_div_eq_prod_gsSq hR'_det a q, ← vol_div_eq_prod_gsSq hR_det a q,
        hEq, hU.vol_eq_of_ge (rowToCol R) le_rfl, hU.vol_eq_of_le (rowToCol R) le_rfl]
  have hprod_pos : 0 < ∏ j ∈ Finset.range q, gsSq (rowToCol R') (a + j) := Finset.prod_pos fun j _ => gsSq_pos hR'_det (a + j)
  have hgs'_pos : 0 < gsSq (rowToCol R') (a + (q - 1)) := gsSq_pos hR'_det (a + (q - 1))
  have hy_H : ∑ c : Fin k, y c ^ 2 ≤ (H * Real.sqrt ((1 + η) / (1 - η))) ^ 2 *
      (∏ j ∈ Finset.range q, gsSq (rowToCol R') (a + j))⁻¹ ^ ((1 : ℝ) / (q : ℝ)) := by
    rw [hprod_eq, mul_pow, Real.sq_sqrt hrat_pos.le]
    have h1 := hy_le_z.trans (mul_le_mul_of_nonneg_left hz_H hrat_pos.le); linarith
  have hinv_le : (1 : ℝ) ≤ (H * Real.sqrt ((1 + η) / (1 - η))) ^ 2 *
      (∏ j ∈ Finset.range q, gsSq (rowToCol R') (a + j))⁻¹ ^ ((1 : ℝ) / (q : ℝ)) *
      gsSq (rowToCol R') (a + (q - 1)) :=
    hcs.trans (mul_le_mul_of_nonneg_right hy_H hgs'_pos.le)
  have hdual_pow : ∏ j ∈ Finset.range q, gsSq (rowToCol R') (a + j) ≤
      (H * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * q) * gsSq (rowToCol R') (a + (q - 1)) ^ q := by
    have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hinv_le q
    rw [one_pow, mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast _ q, ← Real.rpow_mul (inv_pos.mpr hprod_pos).le] at h1
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    rw [one_div_mul_cancel hq_ne, Real.rpow_one] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hprod_pos.le
    rw [mul_one] at h2
    have hcancel : (∏ j ∈ Finset.range q, gsSq (rowToCol R') (a + j)) *
        ((H * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * q) * (∏ j ∈ Finset.range q, gsSq (rowToCol R') (a + j))⁻¹ *
          gsSq (rowToCol R') (a + (q - 1)) ^ q) =
        (H * Real.sqrt ((1 + η) / (1 - η))) ^ (2 * q) * gsSq (rowToCol R') (a + (q - 1)) ^ q := by
      field_simp [hprod_pos.ne']
    linarith
  set i := k - q - a
  have ha_eq : k - q - i = a := by omega
  have hstep := rowDualBlockStep_backward_of_gsSq_prod (n := k) (κ := q - 1) (i := i)
    (by omega) hR_det hheff_pos (by simpa only [show q - 1 + 1 = q by omega, ha_eq] using hblk)
    (by simpa only [show q - 1 + 1 = q by omega, ha_eq, show k - (i + 1) = a + (q - 1) by omega] using hdual_pow)
  simpa only [show q - 1 + 1 = q by omega, ha_eq, show k - (i + 1) = a + q - 1 by omega,
    show k - i = a + q by omega, show k - (i + q) = a by omega] using hstep

-- =====================================================================
-- Section 4: Master `Step 0` `b_max(m)` Bound (Prefix-Drop + `UVec-DBKZ(28)`)
-- =====================================================================

/-- **Master `Step 0` `b_max(m)` Theorem (`40 ≤ m ≤ 65`):**
If `C` passes the fixed-point `log2_fp` prefix-drop check (no suffix index `j` dropped `det^{1/(j+1)}`)
and satisfies `halfDev C 1 ≤ v / SCALE` for `evalPrunedDBKZ 28 4 LOG_A_136_UB LOG_H28_UB m = some v`,
then EVERY GSO norm `j < m` satisfies `√(gsSq C j) ≤ exp(bmaxLogBound m / SCALE) * |det C|^{1/m}`! -/
theorem step0_bmax_of_no_prefix_drop {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    {C : Basis m} (hC : C.det ≠ 0)
    (hy1 : ∀ v, evalPrunedDBKZ 28 4 LOG_A_136_UB LOG_H28_UB m = some v →
      halfDev C 1 ≤ (v : ℝ) / (SCALE : ℝ))
    (hno_drop : ∀ j < m, Real.sqrt (gsSq C j) ≤ ((10001 : ℝ) / 10000) * Real.sqrt (gsSq C 0)) :
    ∀ j < m, Real.sqrt (gsSq C j) ≤ Real.exp ((bmaxLogBound m : ℝ) / (SCALE : ℝ)) * (|(C.det : ℝ)|) ^ ((1 : ℝ) / (m : ℝ)) := by
  obtain ⟨v, hev, hle⟩ := cert_step0_bmax hm40 hm65
  have hS : (0 : ℝ) < (SCALE : ℝ) := by unfold SCALE; positivity
  have hdet_pos : (0 : ℝ) < |(C.det : ℝ)| := abs_pos.mpr (by exact_mod_cast hC)
  have hdet_pow : 0 < (|(C.det : ℝ)|) ^ ((1 : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos hdet_pos _
  have hb0 : Real.sqrt (gsSq C 0) ≤ Real.exp ((v : ℝ) / (SCALE : ℝ)) * (|(C.det : ℝ)|) ^ ((1 : ℝ) / (m : ℝ)) := by
    have h1 := Real.exp_le_exp.mpr (hy1 v hev)
    rw [halfDev_one_exp (by omega) hC, div_le_iff₀ hdet_pow] at h1
    exact h1
  intro j hj
  have hslack : ((10001 : ℝ) / 10000) ≤ Real.exp ((LOG_SLACK_UB : ℝ) / (SCALE : ℝ)) := by
    calc ((10001 : ℝ) / 10000) = Real.exp (Real.log ((10001 : ℝ) / 10000)) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp ((LOG_SLACK_UB : ℝ) / (SCALE : ℝ)) := Real.exp_le_exp.mpr log_slack_le
  have hcomb : ((v : ℝ) + (LOG_SLACK_UB : ℝ)) / (SCALE : ℝ) ≤ (bmaxLogBound m : ℝ) / (SCALE : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle) hS.le
  calc Real.sqrt (gsSq C j)
      ≤ ((10001 : ℝ) / 10000) * Real.sqrt (gsSq C 0) := hno_drop j hj
    _ ≤ Real.exp ((LOG_SLACK_UB : ℝ) / (SCALE : ℝ)) * (Real.exp ((v : ℝ) / (SCALE : ℝ)) * (|(C.det : ℝ)|) ^ ((1 : ℝ) / (m : ℝ))) :=
        mul_le_mul hslack hb0 (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (((v : ℝ) + (LOG_SLACK_UB : ℝ)) / (SCALE : ℝ)) * (|(C.det : ℝ)|) ^ ((1 : ℝ) / (m : ℝ)) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp ((bmaxLogBound m : ℝ) / (SCALE : ℝ)) * (|(C.det : ℝ)|) ^ ((1 : ℝ) / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcomb) hdet_pow.le

end Submission.Step0
