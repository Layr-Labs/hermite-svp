import Submission.Tower.FullProgramProbFlag
import Submission.Tower.FullProgramProbSelectGrid
import Submission.Tower.TowerTrialProb

/-!
# Geometry, Banaszczyk Tail, Level-1 Monotonicity & Warmup/Slack Bounds (`FullProgramProbBridgeGeom`)

Self-contained geometric and analytic bridge lemmas consumed by `FullProgramProbBridge.lean`:
1. **`tPsi_ge_eight_tenths`:** Uniform lower bound `8 / 10 ≤ s0_min / (chiNum / 1000)` across all
   `40 ≤ m ≤ 65` (Light, Heavy, Scale-A).
2. **`primal_B_norm_to_B_sup_sum_le`:** Exact unimodular `ℤ`-injection lifting the `B_norm`
   short-vector Gaussian sum `rhoG` into `B_sup` under `Step1OutcomeValid`.
3. **`cycleSublattice_banaszczyk_tail_le`:** Exact zero-`ε`-loss Banaszczyk Gaussian tail bound
   on ANY `cycleSublattice M C` (`≤ Real.sqrt ((86 / 1000) ^ m)` at radius `(9/10) * √m * s`).
4. **`lvl1MissBound_le_exp_E1000`:** Exact denominator monotonicity canceling the `100001 / 100000`
   margin to prove `G.lvl1MissBound ≤ Real.exp (-((S.E1000 : ℝ) / 1000))`.
5. **`babaiBound_le_6e_6`, `warmup_term_le_1e_6`, `klein_tail_le_1e_6`:** Total auxiliary slack
   `< 1 / 100000` across all `40 ≤ m ≤ 65`, Light & Heavy, absorbed into `S.huf2_le`!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Submission.Tower

open scoped BigOperators ENNReal Matrix
open Real Submission.Common Submission.Math.GaussianPoisson Submission.Math.TowerDistortion
open Submission.Math.FlagHom (InvMod2Matrix cycleSublattice dualSubspace)

-- =====================================================================
-- Section 1: Uniform `t_psi ≥ 8 / 10` Lower Bound (`tPsi_ge_eight_tenths`)
-- =====================================================================

private theorem tPsi_ge_eight_tenths_nat :
    ∀ idx : Fin 26,
      let m := 40 + idx.val
      let dp := dimParams m
      let chiL := chiLight1Fifo m
      let chiH := chiHeavy1Fifo m
      1000 * (8 * chiL * 2 ^ 32) ^ 2 ≤ 999 * (10000 * dp.s0LightFp32) ^ 2 ∧
      1000 * (8 * chiH * 2 ^ 32) ^ 2 ≤ 999 * (10000 * dp.s0HeavyFp32) ^ 2 ∧
      (dp.isTwoScale = true →
        1000 * (8 * chiL * 2 ^ 32) ^ 2 ≤ 999 * (10000 * dp.s0ScaleAFp32) ^ 2) := by
  decide

/-- Uniform lower bound `8 / 10 ≤ s0_min / (chiNum / 1000)` across all `40 ≤ m ≤ 65`
(Light, Heavy, and Scale-A). -/
theorem tPsi_ge_eight_tenths {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (isHeavy isScaleA : Bool) (h2s : isScaleA = true → (dimParams m).isTwoScale = true) :
    let dp := dimParams m
    let s0Fp32 := if isHeavy then dp.s0HeavyFp32 else if isScaleA then dp.s0ScaleAFp32 else dp.s0LightFp32
    let chiNum := if isHeavy then chiHeavy1Fifo m else chiLight1Fifo m
    (8 / 10 : ℝ) ≤ (Real.sqrt (999 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32)) / ((chiNum : ℝ) / 1000) := by
  intro dp s0Fp32 chiNum
  have hnat_all := tPsi_ge_eight_tenths_nat ⟨m - 40, by omega⟩
  simp only [show 40 + (m - 40) = m by omega, show dimParams m = dp from rfl] at hnat_all
  have hnat : 1000 * (8 * chiNum * 2 ^ 32) ^ 2 ≤ 999 * (10000 * s0Fp32) ^ 2 := by
    cases isHeavy
    · cases isScaleA
      · exact hnat_all.1
      · exact hnat_all.2.2 (h2s rfl)
    · exact hnat_all.2.1
  have hchi_pos : 0 < chiNum := by
    cases isHeavy
    · exact lt_of_lt_of_le (by decide) (validChiNum_ge_1415 (chiLight1Fifo_valid hm40 hm65))
    · exact lt_of_lt_of_le (by decide) (validChiNum_ge_1415 (chiHeavy1Fifo_valid hm40 hm65))
  have hchiR : (0 : ℝ) < (chiNum : ℝ) / 1000 := div_pos (by exact_mod_cast hchi_pos) (by norm_num)
  rw [le_div_iff₀ hchiR]
  have hsq : ((8 / 10 : ℝ) * ((chiNum : ℝ) / 1000)) ^ 2 ≤
      (Real.sqrt (999 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32)) ^ 2 := by
    conv_rhs => rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hR : (1000 : ℝ) * ((8 : ℝ) * (chiNum : ℝ) * (2 : ℝ) ^ 32) ^ 2 ≤
        999 * ((10000 : ℝ) * (s0Fp32 : ℝ)) ^ 2 := by exact_mod_cast hnat
    have hpos : (0 : ℝ) < 1000 * (10000 : ℝ) ^ 2 * ((2 : ℝ) ^ 32) ^ 2 := by positivity
    rw [show ((8 / 10 : ℝ) * ((chiNum : ℝ) / 1000)) ^ 2 =
          (1000 * ((8 : ℝ) * (chiNum : ℝ) * (2 : ℝ) ^ 32) ^ 2) / (1000 * (10000 : ℝ) ^ 2 * ((2 : ℝ) ^ 32) ^ 2) by
          field_simp; ring,
        show (999 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 =
          (999 * ((10000 : ℝ) * (s0Fp32 : ℝ)) ^ 2) / (1000 * (10000 : ℝ) ^ 2 * ((2 : ℝ) ^ 32) ^ 2) by
          field_simp]
    exact div_le_div_of_nonneg_right hR hpos.le
  have hnn1 : 0 ≤ Real.sqrt (999 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) := by positivity
  have hnn2 : 0 ≤ (8 / 10 : ℝ) * ((chiNum : ℝ) / 1000) := by positivity
  nlinarith only [hsq, hnn1, hnn2]

-- =====================================================================
-- Section 2: Primal `ℤ`-Injection `B_norm → B_sup` (`primal_B_norm_to_B_sup_sum_le`)
-- =====================================================================

/-- Exact unimodular primal injection lifting `rhoG` on `B_norm` into the `isShort`-filtered
Gaussian sum on `B_sup = (1 / pv) • (B_norm * (superBasisMat m pv psi * Uᵀ))`. -/
theorem primal_B_norm_to_B_sup_sum_le {m pv : Nat} (hm1 : 1 ≤ m) (hpv : 0 < pv) (psi : List Nat)
    (B_norm : Matrix (Fin m) (Fin m) ℝ) (hdet1 : |B_norm.det| = 1)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : |U.det| = 1)
    {s0_real T_hit : ℝ} (hs0 : 0 < s0_real) (isShort : (Fin m → ℤ) → Bool)
    (hshort : ∀ w z : Fin m → ℤ, z ≠ 0 →
      (((1 : ℝ) / (pv : ℝ)) • (B_norm * ((superBasisMat m pv psi * Uᵀ).map Int.cast))).mulVec (liftZ w) =
        B_norm.mulVec (liftZ z) →
      vecSqNorm (B_norm.mulVec (liftZ z)) ≤ T_hit → isShort w = true) :
    let B_sup : Matrix (Fin m) (Fin m) ℝ :=
      ((1 : ℝ) / (pv : ℝ)) • (B_norm * ((superBasisMat m pv psi * Uᵀ).map Int.cast))
    (∑' z : Fin m → ℤ,
      if z ≠ 0 ∧ vecSqNorm (B_norm.mulVec (liftZ z)) ≤ T_hit then
        gaussianRho s0_real (B_norm.mulVec (liftZ z))
      else 0) ≤
    ∑' w : Fin m → ℤ, if isShort w = true then gaussianRho s0_real (B_sup.mulVec (liftZ w)) else 0 := by
  intro B_sup
  have hpvR : (0 : ℝ) < (pv : ℝ) := by exact_mod_cast hpv
  have hpvZ : (pv : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hpv.ne'
  have hdetS : B_sup.det ≠ 0 := B_sup_det_ne_zero hm1 hpv psi B_norm hdet1 U hU
  have hUd_sq : U.det * U.det = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hU with h1 | hm1'
    · rw [h1]; decide
    · rw [hm1']; decide
  set U_inv : Matrix (Fin m) (Fin m) ℤ := U.det • Uᵀ.adjugate
  have hUT_mul : Uᵀ * U_inv = 1 := by
    dsimp only [U_inv]; rw [Matrix.mul_smul, Matrix.mul_adjugate, Matrix.det_transpose, smul_smul, hUd_sq, one_smul]
  have hUinv_mul : U_inv * Uᵀ = 1 := by
    dsimp only [U_inv]; rw [Matrix.smul_mul, Matrix.adjugate_mul, Matrix.det_transpose, smul_smul, hUd_sq, one_smul]
  set M_Z : Matrix (Fin m) (Fin m) ℤ := superBasisMat m pv psi * Uᵀ
  set M_invZ : Matrix (Fin m) (Fin m) ℤ := U_inv * superInvMat m pv psi
  have hM_mul : M_Z * M_invZ = (pv : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
    calc M_Z * M_invZ = superBasisMat m pv psi * (Uᵀ * U_inv) * superInvMat m pv psi := by
            dsimp only [M_Z, M_invZ]; simp only [Matrix.mul_assoc]
      _ = superBasisMat m pv psi * superInvMat m pv psi := by rw [hUT_mul, Matrix.mul_one]
      _ = (pv : ℤ) • 1 := superBasisMat_mul_superInvMat hm1 psi
  let φ : (Fin m → ℤ) → (Fin m → ℤ) := fun z => M_invZ.mulVec z
  have hφ_inj : Function.Injective φ := fun z1 z2 heq => by
    have h1 := congrArg M_Z.mulVec heq
    dsimp only [φ] at h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    funext i
    have hi := congrFun h1 i
    simp only [Pi.smul_apply, smul_eq_mul] at hi
    exact mul_left_cancel₀ hpvZ hi
  have hvec_eq : ∀ z : Fin m → ℤ, B_sup.mulVec (liftZ (φ z)) = B_norm.mulVec (liftZ z) := fun z => by
    have hcast : (M_Z.map (Int.cast : ℤ → ℝ)).mulVec (liftZ (φ z)) = (pv : ℝ) • liftZ z := by
      have hZ : M_Z.mulVec (φ z) = (pv : ℤ) • z := by
        dsimp only [φ]; rw [Matrix.mulVec_mulVec, hM_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      funext i
      have hi := congrFun hZ i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, liftZ, Pi.smul_apply, smul_eq_mul] at hi ⊢
      have hR : ((∑ j : Fin m, M_Z i j * φ z j : ℤ) : ℝ) = (((pv : ℤ) * z i : ℤ) : ℝ) := by exact_mod_cast hi
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hR
    dsimp only [B_sup]
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hcast, Matrix.mulVec_smul, smul_smul,
        one_div_mul_cancel hpvR.ne', one_smul]
  have hsum_Bsup : Summable (fun w : Fin m → ℤ =>
      if isShort w = true then gaussianRho s0_real (B_sup.mulVec (liftZ w)) else 0) :=
    Summable.of_nonneg_of_le
      (fun w => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
      (fun w => by split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le])
      (by simpa only [add_zero] using summable_latticeGaussian B_sup hdetS hs0 0)
  have hsum_comp : Summable (fun z : Fin m → ℤ =>
      if isShort (φ z) = true then gaussianRho s0_real (B_sup.mulVec (liftZ (φ z))) else 0) :=
    hsum_Bsup.comp_injective hφ_inj
  have hsum_lhs : Summable (fun z : Fin m → ℤ =>
      if z ≠ 0 ∧ vecSqNorm (B_norm.mulVec (liftZ z)) ≤ T_hit then
        gaussianRho s0_real (B_norm.mulVec (liftZ z))
      else 0) :=
    Summable.of_nonneg_of_le
      (fun z => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
      (fun z => by
        by_cases h : z ≠ 0 ∧ vecSqNorm (B_norm.mulVec (liftZ z)) ≤ T_hit
        · rw [ite_eq_left h, ite_eq_left (hshort (φ z) z h.1 (hvec_eq z) h.2), hvec_eq z]
        · rw [ite_eq_right h]; split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
      hsum_comp
  have hle1 : (∑' z : Fin m → ℤ,
        if z ≠ 0 ∧ vecSqNorm (B_norm.mulVec (liftZ z)) ≤ T_hit then
          gaussianRho s0_real (B_norm.mulVec (liftZ z))
        else 0) ≤
      ∑' z : Fin m → ℤ, if isShort (φ z) = true then gaussianRho s0_real (B_sup.mulVec (liftZ (φ z))) else 0 :=
    hsum_lhs.tsum_le_tsum (fun z => by
      by_cases h : z ≠ 0 ∧ vecSqNorm (B_norm.mulVec (liftZ z)) ≤ T_hit
      · rw [ite_eq_left h, ite_eq_left (hshort (φ z) z h.1 (hvec_eq z) h.2), hvec_eq z]
      · rw [ite_eq_right h]; split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl]) hsum_comp
  refine hle1.trans ?_
  classical
  let g : (Fin m → ℤ) → ℝ := fun w => if isShort w = true then gaussianRho s0_real (B_sup.mulVec (liftZ w)) else 0
  let gR : (Fin m → ℤ) → ℝ := fun w => if w ∈ Set.range φ then g w else 0
  have hg_nn : ∀ w, 0 ≤ g w := fun w => by dsimp only [g]; split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl]
  have hgR_le : ∀ w, gR w ≤ g w := fun w => by
    dsimp only [gR]
    by_cases h : w ∈ Set.range φ
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact hg_nn w
  have hsum_gR : Summable gR :=
    Summable.of_nonneg_of_le (fun w => by dsimp only [gR]; split_ifs <;> [exact hg_nn w; exact le_rfl])
      hgR_le hsum_Bsup
  have hbij : (∑' z : Fin m → ℤ, g (φ z)) = ∑' w : Fin m → ℤ, gR w :=
    (tsum_eq_tsum_of_ne_zero_bij (fun x : Function.support (fun z => g (φ z)) => φ x.val)
      (fun _ _ h => Subtype.ext (hφ_inj h))
      (fun w hw => by
        have hmem : w ∈ Set.range φ := by by_contra hnr; apply hw; dsimp only [gR]; rw [ite_eq_right hnr]
        rcases hmem with ⟨z, rfl⟩
        refine ⟨⟨z, fun h0 => hw (by dsimp only [gR]; rw [ite_eq_left ⟨z, rfl⟩]; exact h0)⟩, rfl⟩)
      (fun x => by dsimp only [gR]; rw [ite_eq_left ⟨x.val, rfl⟩])).symm
  exact (le_of_eq hbij).trans (hsum_gR.tsum_le_tsum hgR_le hsum_Bsup)

-- =====================================================================
-- Section 3: Exact Zero-`ε`-Loss Banaszczyk Tail on `cycleSublattice M C`
-- =====================================================================

/-- Exact numeric bound `(2 * π * (9/10)^2) * exp(1 - 2 * π * (9/10)^2) ≤ 86 / 1000`
via 6-term Taylor lower bound on `exp(t - 1)`. -/
theorem banaszczyk_c90_le_86_1000 :
    let t : ℝ := 2 * Real.pi * (9 / 10 : ℝ) ^ 2
    1 < t ∧ t * Real.exp (1 - t) ≤ 86 / 1000 := by
  intro t
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by have := Real.pi_gt_d20; linarith
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by have := Real.pi_lt_d20; linarith
  have ht_lo : (5089 / 1000 : ℝ) < t := by dsimp only [t]; nlinarith only [hpi_lo]
  have ht_hi : t < (5090 / 1000 : ℝ) := by dsimp only [t]; nlinarith only [hpi_hi]
  refine ⟨by linarith only [ht_lo], ?_⟩
  set x : ℝ := t - 1
  have hx_lo : (4089 / 1000 : ℝ) < x := by dsimp only [x]; linarith only [ht_lo]
  have hsum_le : (∑ i ∈ Finset.range 11, x ^ i / (i.factorial : ℝ)) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg (by linarith only [hx_lo]) 11
  have hpoly : (592 / 10 : ℝ) ≤ ∑ i ∈ Finset.range 11, x ^ i / (i.factorial : ℝ) := by
    have hnum : (592 / 10 : ℝ) ≤ ∑ i ∈ Finset.range 11, (4089 / 1000 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hnum.trans (Finset.sum_le_sum fun i _ =>
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hx_lo.le i) (Nat.cast_nonneg _))
  have hexp_ge : (592 / 10 : ℝ) ≤ Real.exp x := hpoly.trans hsum_le
  have hinv : Real.exp (1 - t) ≤ 10 / 592 := by
    rw [show 1 - t = -x by dsimp only [x]; ring, Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hexp_ge).trans (by norm_num)
  have hmul : t * Real.exp (1 - t) ≤ (5090 / 1000 : ℝ) * (10 / 592) :=
    mul_le_mul ht_hi.le hinv (Real.exp_pos _).le (by norm_num)
  exact hmul.trans (by norm_num)

/-- **Zero-`ε`-Loss Banaszczyk Tail on ANY `cycleSublattice M C`:**
Using `cycleSublattice_shifted_poisson` at `shift = 0` (where every dual term has `cos 0 = 1 ≥ 0`),
for EVERY `c > 1`, `Z(M, c s) ≤ c^m * Z(M, s)` with **CONSTANT 1** and **NO smoothing condition**!
At radius `(9/10) * √m * s`, the tail fraction is `≤ Real.sqrt ((86 / 1000) ^ m)`! -/
theorem cycleSublattice_banaszczyk_tail_le {m C : Nat} (hC : C ≤ m)
    (B : Matrix (Fin m) (Fin m) ℝ) (hdet : B.det ≠ 0)
    (M : InvMod2Matrix m) {s : ℝ} (hs : 0 < s) :
    let Z := ∑' w : {w : Fin m → ℤ // w ∈ cycleSublattice M C}, gaussianRho s (B.mulVec (liftZ w.val))
    (∑' w : {w : Fin m → ℤ // w ∈ cycleSublattice M C},
      if ((9 / 10 : ℝ) * Real.sqrt (m : ℝ) * s) ^ 2 < vecSqNorm (B.mulVec (liftZ w.val)) then
        gaussianRho s (B.mulVec (liftZ w.val)) / Z
      else 0) ≤ Real.sqrt ((86 / 1000 : ℝ) ^ m) := by
  intro Z
  set t : ℝ := 2 * Real.pi * (9 / 10 : ℝ) ^ 2
  obtain ⟨ht1, hban⟩ := banaszczyk_c90_le_86_1000
  have ht_pos : 0 < t := lt_trans zero_lt_one ht1
  set c : ℝ := Real.sqrt t
  have hc1 : 1 ≤ c := by dsimp only [c]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht1.le
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hcs_pos : 0 < c * s := mul_pos hc_pos hs
  have hc_sq : c ^ 2 = t := Real.sq_sqrt ht_pos.le
  -- 1) `Z(c * s) ≤ c^m * Z(s)` directly from `cycleSublattice_shifted_poisson` at `shift = 0`!
  have hZ_scale : (∑' w : {w : Fin m → ℤ // w ∈ cycleSublattice M C}, gaussianRho (c * s) (B.mulVec (liftZ w.val))) ≤
      c ^ m * Z := by
    have hp1 := cycleSublattice_shifted_poisson hC B hdet M hs 0
    have hp2 := cycleSublattice_shifted_poisson hC B hdet M hcs_pos 0
    simp only [add_zero, zero_dotProduct, mul_zero, Real.cos_zero, mul_one] at hp1 hp2
    dsimp only [Z]; rw [hp1, hp2]
    have hinvT_det : ((B⁻¹)ᵀ).det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hdet
    have hsum1 : Summable (fun y : Fin m → ℤ =>
        if ∃ u ∈ dualSubspace m C, (M.P.map Int.cast)ᵀ *ᵥ u = fun i => (y i : ZMod 2) then
          gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y))
        else 0) :=
      Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
        (fun y => by split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le])
        (by simpa only [add_zero] using summable_latticeGaussian (B⁻¹)ᵀ hinvT_det (div_pos (by norm_num) hs) 0)
    have hsum2 : Summable (fun y : Fin m → ℤ =>
        if ∃ u ∈ dualSubspace m C, (M.P.map Int.cast)ᵀ *ᵥ u = fun i => (y i : ZMod 2) then
          gaussianRho (2 / (c * s)) ((B⁻¹)ᵀ.mulVec (liftZ y))
        else 0) :=
      Summable.of_nonneg_of_le (fun y => by split_ifs <;> [exact (gaussianRho_pos _ _).le; exact le_rfl])
        (fun y => by split_ifs <;> [exact le_rfl; exact (gaussianRho_pos _ _).le])
        (by simpa only [add_zero] using summable_latticeGaussian (B⁻¹)ᵀ hinvT_det (div_pos (by norm_num) hcs_pos) 0)
    have hpt : ∀ y : Fin m → ℤ,
        (if ∃ u ∈ dualSubspace m C, (M.P.map Int.cast)ᵀ *ᵥ u = fun i => (y i : ZMod 2) then
          gaussianRho (2 / (c * s)) ((B⁻¹)ᵀ.mulVec (liftZ y))
        else 0) ≤
        (if ∃ u ∈ dualSubspace m C, (M.P.map Int.cast)ᵀ *ᵥ u = fun i => (y i : ZMod 2) then
          gaussianRho (2 / s) ((B⁻¹)ᵀ.mulVec (liftZ y))
        else 0) := fun y => by
      split_ifs
      · unfold gaussianRho; apply Real.exp_le_exp.mpr
        rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
        have hsq : (2 / (c * s)) ^ 2 ≤ (2 / s) ^ 2 := by
          apply pow_le_pow_left₀ (by positivity)
          exact div_le_div_of_nonneg_left (by norm_num) hs (le_mul_of_one_le_left hs.le hc1)
        exact div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le (vecSqNorm_nonneg _)) (pow_pos (div_pos (by norm_num) hcs_pos) 2) hsq
      · exact le_rfl
    have hts := hsum2.tsum_le_tsum hpt hsum1
    have hpow : (c * s) ^ m / ((2 : ℝ) ^ C * |B.det|) = c ^ m * (s ^ m / ((2 : ℝ) ^ C * |B.det|)) := by
      rw [mul_pow]; ring
    rw [hpow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hts (by positivity)) (by positivity)
  -- 2) Positivity of `Z` (since `0 ∈ cycleSublattice M C`)
  have hsum_Z : Summable (fun w : {w : Fin m → ℤ // w ∈ cycleSublattice M C} =>
      gaussianRho s (B.mulVec (liftZ w.val))) :=
    (show Summable (fun w : Fin m → ℤ => gaussianRho s (B.mulVec (liftZ w))) from by
      simpa only [add_zero] using summable_latticeGaussian B hdet hs 0).subtype _
  have hsum_Zcs : Summable (fun w : {w : Fin m → ℤ // w ∈ cycleSublattice M C} =>
      gaussianRho (c * s) (B.mulVec (liftZ w.val))) :=
    (show Summable (fun w : Fin m → ℤ => gaussianRho (c * s) (B.mulVec (liftZ w))) from by
      simpa only [add_zero] using summable_latticeGaussian B hdet hcs_pos 0).subtype _
  have h0_mem : (0 : Fin m → ℤ) ∈ cycleSublattice M C := by
    unfold cycleSublattice; intro i _
    simp only [Matrix.mulVec_zero, Pi.zero_apply, dvd_zero]
  have hZ_pos : 0 < Z := lt_of_lt_of_le (gaussianRho_pos _ _)
    (hsum_Z.le_tsum ⟨0, h0_mem⟩ fun _ _ => (gaussianRho_pos _ _).le)
  -- 3) Pointwise Chernoff tilting: `‖v‖² > (9/10 √m s)² ⇒ ρ_s(v) ≤ exp(-(t - 1) * m / 2) * ρ_{c s}(v)`
  have hchern : ∀ w : {w : Fin m → ℤ // w ∈ cycleSublattice M C},
      (if ((9 / 10 : ℝ) * Real.sqrt (m : ℝ) * s) ^ 2 < vecSqNorm (B.mulVec (liftZ w.val)) then
        gaussianRho s (B.mulVec (liftZ w.val)) / Z
      else 0) ≤
      (Real.exp (-((t - 1) * (m : ℝ) / 2)) / Z) * gaussianRho (c * s) (B.mulVec (liftZ w.val)) := fun w => by
    by_cases hgt : ((9 / 10 : ℝ) * Real.sqrt (m : ℝ) * s) ^ 2 < vecSqNorm (B.mulVec (liftZ w.val))
    · rw [ite_eq_left hgt, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      unfold gaussianRho; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have hrad : ((9 / 10 : ℝ) * Real.sqrt (m : ℝ) * s) ^ 2 = (9 / 10 : ℝ) ^ 2 * (m : ℝ) * s ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      rw [hrad] at hgt
      have hfac : Real.pi * (1 - 1 / t) * (9 / 10 : ℝ) ^ 2 = (t - 1) / 2 := by
        dsimp only [t]; field_simp [ht_pos.ne']
      have hcs2 : (c * s) ^ 2 = t * s ^ 2 := by rw [mul_pow, hc_sq]
      rw [hcs2]
      have hdiff : -Real.pi * vecSqNorm (B.mulVec (liftZ w.val)) / (t * s ^ 2) -
          (-Real.pi * vecSqNorm (B.mulVec (liftZ w.val)) / s ^ 2) =
          Real.pi * (1 - 1 / t) * (vecSqNorm (B.mulVec (liftZ w.val)) / s ^ 2) := by
        field_simp [ht_pos.ne', hs.ne']; ring
      have h1 : (9 / 10 : ℝ) ^ 2 * (m : ℝ) ≤ vecSqNorm (B.mulVec (liftZ w.val)) / s ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hs)]; linarith only [hgt]
      have h2 : (t - 1) * (m : ℝ) / 2 ≤
          Real.pi * (1 - 1 / t) * (vecSqNorm (B.mulVec (liftZ w.val)) / s ^ 2) := by
        calc (t - 1) * (m : ℝ) / 2 = Real.pi * (1 - 1 / t) * ((9 / 10 : ℝ) ^ 2 * (m : ℝ)) := by
              rw [← mul_assoc, hfac]; ring
          _ ≤ Real.pi * (1 - 1 / t) * (vecSqNorm (B.mulVec (liftZ w.val)) / s ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ((div_le_one ht_pos).mpr ht1.le)))
      linarith only [hdiff, h2]
    · rw [ite_eq_right hgt]
      exact mul_nonneg (div_nonneg (Real.exp_pos _).le hZ_pos.le) (gaussianRho_pos _ _).le
  have hsum_tail : Summable (fun w : {w : Fin m → ℤ // w ∈ cycleSublattice M C} =>
      if ((9 / 10 : ℝ) * Real.sqrt (m : ℝ) * s) ^ 2 < vecSqNorm (B.mulVec (liftZ w.val)) then
        gaussianRho s (B.mulVec (liftZ w.val)) / Z
      else 0) :=
    Summable.of_nonneg_of_le (fun w => by split_ifs <;> [exact div_nonneg (gaussianRho_pos _ _).le hZ_pos.le; exact le_rfl])
      hchern (hsum_Zcs.mul_left _)
  have htsum_le := hsum_tail.tsum_le_tsum hchern (hsum_Zcs.mul_left _)
  rw [tsum_mul_left] at htsum_le
  have hcomb : (Real.exp (-((t - 1) * (m : ℝ) / 2)) / Z) *
      (∑' w : {w : Fin m → ℤ // w ∈ cycleSublattice M C}, gaussianRho (c * s) (B.mulVec (liftZ w.val))) ≤
      Real.exp (-((t - 1) * (m : ℝ) / 2)) * c ^ m := by
    calc _ ≤ (Real.exp (-((t - 1) * (m : ℝ) / 2)) / Z) * (c ^ m * Z) :=
          mul_le_mul_of_nonneg_left hZ_scale (by positivity)
      _ = Real.exp (-((t - 1) * (m : ℝ) / 2)) * c ^ m := by field_simp [hZ_pos.ne']
  refine (htsum_le.trans hcomb).trans ?_
  have hsq_eq : (Real.exp (-((t - 1) * (m : ℝ) / 2)) * c ^ m) ^ 2 = (t * Real.exp (1 - t)) ^ m := by
    conv_lhs => rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul, mul_comm m 2, pow_mul, hc_sq]
    conv_rhs => rw [mul_pow, ← Real.exp_nat_mul, mul_comm]
    congr 1; congr 1; push_cast; ring
  have hsq_le : (Real.exp (-((t - 1) * (m : ℝ) / 2)) * c ^ m) ^ 2 ≤ (86 / 1000 : ℝ) ^ m := by
    rw [hsq_eq]
    exact pow_le_pow_left₀ (mul_nonneg ht_pos.le (Real.exp_pos _).le) hban m
  rw [← Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (pow_nonneg hc_pos.le m))]
  exact Real.sqrt_le_sqrt hsq_le

-- =====================================================================
-- Section 4: Level-1 Denominator Monotonicity (`lvl1MissBound_le_exp_E1000`)
-- =====================================================================

/-- Exact 1-FIFO `lvl1MissBound` reduction to `Real.exp (-((E1000 : ℝ) / 1000))`:
uses `(y^2 f + 1/y) ≥ (x^2 f + 1/x)` for `1 ≤ x ≤ y, 1 ≤ f` and `K1_c ≤ (100001 / 100000) * alpha_c * K2_c`
to cancel the `100001 / 100000` factor in `PrimeTrialSpec.hscale` with ZERO extra assumptions! -/
theorem lvl1MissBound_le_exp_E1000 {K2 f2 A0 S_ideal K2_c f2_c alpha_c K1_c L0_c A0_c rhoP E_real : ℝ}
    {N : Nat}
    (hK2_1 : 1 ≤ K2) (hK2_le : K2 ≤ K2_c)
    (hf2_1 : 1 ≤ f2) (hf2_le : f2 ≤ f2_c)
    (halpha_c : K2_c ^ 2 * f2_c ≤ alpha_c)
    (hK1_c_pos : 0 < K1_c) (hK1_c_ub : K1_c ≤ (100001 / 100000 : ℝ) * alpha_c * K2_c)
    (hA0_pos : 0 < A0) (hA0_le : A0 ≤ A0_c)
    (hL0_nn : 0 ≤ L0_c) (hrhoP_nn : 0 ≤ rhoP)
    (hS_num : L0_c * rhoP ≤ S_ideal / (K2 ^ 3 * f2) ^ 2)
    (hE_lb : E_real * (100001 / 100000 : ℝ) ≤
      (L0_c * rhoP) * (((N - 1 : Nat) : ℝ) ^ 2) /
        (((1 + K1_c) * alpha_c / K1_c) * ((N - 1 : Nat) : ℝ) + 4 * (alpha_c ^ 2 / K1_c) * A0_c)) :
    let alpha := K2 ^ 2 * f2
    let K_span := K2 ^ 3 * f2
    Real.exp (-((S_ideal / K_span ^ 2) * (((N - 1 : Nat) : ℝ) ^ 2) /
      (((1 + K_span) * alpha / K_span) * ((N - 1 : Nat) : ℝ) +
        4 * (alpha ^ 2 / K_span) * A0))) ≤ Real.exp (-E_real) := by
  intro alpha K_span
  have hK2_pos : 0 < K2 := lt_of_lt_of_le zero_lt_one hK2_1
  have hK2c_ge1 : 1 ≤ K2_c := hK2_1.trans hK2_le
  have hK2c_pos : 0 < K2_c := lt_of_lt_of_le zero_lt_one hK2c_ge1
  have hf2_pos : 0 < f2 := lt_of_lt_of_le zero_lt_one hf2_1
  have hf2c_ge1 : 1 ≤ f2_c := hf2_1.trans hf2_le
  have halpha_pos : 0 < alpha := mul_pos (pow_pos hK2_pos 2) hf2_pos
  have hKspan_pos : 0 < K_span := mul_pos (pow_pos hK2_pos 3) hf2_pos
  have halphac_pos : 0 < alpha_c := lt_of_lt_of_le (by positivity) halpha_c
  have hA0c_pos : 0 < A0_c := lt_of_lt_of_le hA0_pos hA0_le
  -- 1) First denominator coefficient: `(1 + K_span) * alpha / K_span = K2^2 * f2 + 1 / K2`
  have hterm1_eq : (1 + K_span) * alpha / K_span = K2 ^ 2 * f2 + 1 / K2 := by
    dsimp only [alpha, K_span]; field_simp [hK2_pos.ne', hf2_pos.ne']; ring
  have hmono_x : K2 ^ 2 * f2 + 1 / K2 ≤ K2_c ^ 2 * f2 + 1 / K2_c := by
    have hdiff : (K2_c ^ 2 * f2 + 1 / K2_c) - (K2 ^ 2 * f2 + 1 / K2) =
        (K2_c - K2) * ((K2_c + K2) * f2 - 1 / (K2 * K2_c)) := by
      field_simp [hK2_pos.ne', hK2c_pos.ne']; ring
    have h1 : 1 / (K2 * K2_c) ≤ 1 := (div_le_one (mul_pos hK2_pos hK2c_pos)).mpr (one_le_mul_of_one_le_of_one_le hK2_1 hK2c_ge1)
    have h2 : (2 : ℝ) ≤ (K2_c + K2) * f2 := by nlinarith only [hK2_1, hK2c_ge1, hf2_1]
    have hnn : 0 ≤ (K2_c - K2) * ((K2_c + K2) * f2 - 1 / (K2 * K2_c)) :=
      mul_nonneg (sub_nonneg.mpr hK2_le) (by linarith only [h1, h2])
    linarith only [hdiff, hnn]
  have hterm1_mid : K2 ^ 2 * f2 + 1 / K2 ≤ alpha_c + 1 / K2_c :=
    hmono_x.trans (add_le_add ((mul_le_mul_of_nonneg_left hf2_le (sq_nonneg K2_c)).trans halpha_c) le_rfl)
  have hinv_K1c : 1 / K2_c ≤ (100001 / 100000 : ℝ) * (alpha_c / K1_c) := by
    rw [show (100001 / 100000 : ℝ) * (alpha_c / K1_c) = ((100001 / 100000 : ℝ) * alpha_c) / K1_c by ring,
        div_le_div_iff₀ hK2c_pos hK1_c_pos, one_mul]
    exact hK1_c_ub
  have hterm1_le : (1 + K_span) * alpha / K_span ≤
      (100001 / 100000 : ℝ) * ((1 + K1_c) * alpha_c / K1_c) := by
    rw [hterm1_eq]
    have hrhs : (100001 / 100000 : ℝ) * ((1 + K1_c) * alpha_c / K1_c) =
        (100001 / 100000 : ℝ) * alpha_c + (100001 / 100000 : ℝ) * (alpha_c / K1_c) := by
      field_simp [hK1_c_pos.ne']; ring
    rw [hrhs]
    exact hterm1_mid.trans (add_le_add (by linarith only [halphac_pos]) hinv_K1c)
  -- 2) Second denominator coefficient: `alpha^2 / K_span = K2 * f2 ≤ alpha_c / K2_c ≤ (100001/100000) * alpha_c^2 / K1_c`
  have hterm2_eq : alpha ^ 2 / K_span = K2 * f2 := by
    dsimp only [alpha, K_span]; field_simp [hK2_pos.ne', hf2_pos.ne']
  have hterm2_le : alpha ^ 2 / K_span ≤ (100001 / 100000 : ℝ) * (alpha_c ^ 2 / K1_c) := by
    rw [hterm2_eq]
    have h1 : K2 * f2 ≤ alpha_c / K2_c := by
      rw [le_div_iff₀ hK2c_pos]
      calc K2 * f2 * K2_c ≤ K2_c * f2_c * K2_c :=
            mul_le_mul_of_nonneg_right (mul_le_mul hK2_le hf2_le hf2_pos.le hK2c_pos.le) hK2c_pos.le
        _ = K2_c ^ 2 * f2_c := by ring
        _ ≤ alpha_c := halpha_c
    have h2 : alpha_c / K2_c ≤ (100001 / 100000 : ℝ) * (alpha_c ^ 2 / K1_c) := by
      calc alpha_c / K2_c = alpha_c * (1 / K2_c) := by ring
        _ ≤ alpha_c * ((100001 / 100000 : ℝ) * (alpha_c / K1_c)) :=
            mul_le_mul_of_nonneg_left hinv_K1c halphac_pos.le
        _ = (100001 / 100000 : ℝ) * (alpha_c ^ 2 / K1_c) := by ring
    exact h1.trans h2
  -- 3) Combine numerator and denominator!
  set den_G := ((1 + K_span) * alpha / K_span) * ((N - 1 : Nat) : ℝ) + 4 * (alpha ^ 2 / K_span) * A0
  set den_c := ((1 + K1_c) * alpha_c / K1_c) * ((N - 1 : Nat) : ℝ) + 4 * (alpha_c ^ 2 / K1_c) * A0_c
  have hden_G_pos : 0 < den_G := by dsimp only [den_G]; positivity
  have hden_c_pos : 0 < den_c := by dsimp only [den_c]; positivity
  have hden_le : den_G ≤ (100001 / 100000 : ℝ) * den_c := by
    dsimp only [den_G, den_c]
    have ha : ((1 + K_span) * alpha / K_span) * ((N - 1 : Nat) : ℝ) ≤
        ((100001 / 100000 : ℝ) * ((1 + K1_c) * alpha_c / K1_c)) * ((N - 1 : Nat) : ℝ) :=
      mul_le_mul_of_nonneg_right hterm1_le (Nat.cast_nonneg _)
    have hb : 4 * (alpha ^ 2 / K_span) * A0 ≤ 4 * ((100001 / 100000 : ℝ) * (alpha_c ^ 2 / K1_c)) * A0_c :=
      mul_le_mul (mul_le_mul_of_nonneg_left hterm2_le (by norm_num)) hA0_le hA0_pos.le (by positivity)
    linarith only [ha, hb]
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff]
  have hE_le : E_real ≤ (L0_c * rhoP) * (((N - 1 : Nat) : ℝ) ^ 2) / ((100001 / 100000 : ℝ) * den_c) := by
    rw [le_div_iff₀ (mul_pos (by norm_num) hden_c_pos)]
    have h1 := (le_div_iff₀ hden_c_pos).mp hE_lb
    linarith only [h1]
  calc E_real ≤ (L0_c * rhoP) * (((N - 1 : Nat) : ℝ) ^ 2) / ((100001 / 100000 : ℝ) * den_c) := hE_le
    _ ≤ (L0_c * rhoP) * (((N - 1 : Nat) : ℝ) ^ 2) / den_G :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hL0_nn hrhoP_nn) (sq_nonneg _)) hden_G_pos hden_le
    _ ≤ (S_ideal / K_span ^ 2) * (((N - 1 : Nat) : ℝ) ^ 2) / den_G :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hS_num (sq_nonneg _)) hden_G_pos.le

-- =====================================================================
-- Section 5: Universal Babai, Warmup & Klein Tail Slack (`≤ 1 / 100000`)
-- =====================================================================

/-- Integer upper bound on the Babai store-failure weight `∑ (coeffs) * KStore`, scaled by `100`
(`KStore l = 118/100` for `l ≥ 2`, `KStore 1 = 1400/100`), matching `GoodTowerData.babaiBound`. -/
private def babaiUnit100 (Lf : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let l := Lf - k
    let sub := babaiUnit100 Lf k
    if 3 ≤ l then 2 * (sub + 118)
    else 3 * sub + 2 * 118

/-- Uniform per-`(m, isHeavy)` upper bound on `opt5CN1Total` covering Scale-A, Scale-B Light, and Heavy. -/
def opt5CMaxN1 (m : Nat) (isHeavy : Bool) : Nat :=
  let dp := dimParams m
  if isHeavy then dp.n1Heavy
  else 1024 * max dp.n1LightMaxDiv1024 (if dp.isTwoScale then scaleAN1Div1024 m 7 else 0)

private def babaiCoeff100 (m : Nat) (isHeavy : Bool) : Nat :=
  let Lf := towerLevels isHeavy
  let warm2 := towerWarmupDraws m isHeavy 2
  let n1 := opt5CMaxN1 m isHeavy
  let bu : Nat → Nat := fun lvl => if Lf < lvl then 0 else babaiUnit100 Lf (Lf + 1 - lvl)
  let sumHi := (List.range (Lf - 2)).foldl (fun acc i =>
    let j := i + 3
    acc + 2 ^ (towerLevelDesc m isHeavy j).a * (bu (j + 1) + 118)) 0
  warm2 * (bu 3 + 118) + n1 * (bu 2 + 1400) + sumHi

/-- Kernel check that `(babaiCoeff100 / 100) * √((86/1000)^m) ≤ 6 / 10^6` across ALL 26 dims `40..65`! -/
private theorem babaiCoeff100_check_all :
    ∀ idx : Fin 26, ∀ isHeavy : Bool,
      let m := 40 + idx.val
      (babaiCoeff100 m isHeavy) ^ 2 * 86 ^ m * 10 ^ 12 ≤ 36 * 100 ^ 2 * 1000 ^ m := by
  decide

private theorem babaiUnit_le_babaiUnit100 {cfg : TowerConfig} {sb : Nat}
    {isShort : (Fin cfg.m → Int) → Bool} (G : GoodTowerData cfg sb isShort)
    {tail : ℝ}
    (htail_le : ∀ l, 1 ≤ l → l ≤ cfg.L_f → G.babaiTail l ≤ tail)
    (hK_le : ∀ l, 2 ≤ l → l ≤ cfg.L_f → G.K l ≤ 118 / 100) :
    ∀ k, k ≤ cfg.L_f - 1 →
      GoodTowerData.babaiUnit.go G k ≤ ((babaiUnit100 cfg.L_f k : ℝ) / 100) * tail := by
  intro k; induction k with
  | zero =>
    intro _; simp only [GoodTowerData.babaiUnit.go, babaiUnit100, Nat.cast_zero, zero_div, zero_mul, le_refl]
  | succ k ih =>
    intro hk
    unfold GoodTowerData.babaiUnit.go babaiUnit100
    dsimp only
    have ihk := ih (by omega)
    have hl_ge2 : 2 ≤ cfg.L_f - k := by omega
    have hl_le : cfg.L_f - k ≤ cfg.L_f := Nat.sub_le _ _
    have hKS : G.KStore (cfg.L_f - k) ≤ 118 / 100 := by
      unfold GoodTowerData.KStore; rw [ite_eq_left hl_ge2]; exact hK_le _ hl_ge2 hl_le
    have hKS_nn : 0 ≤ G.KStore (cfg.L_f - k) := by
      unfold GoodTowerData.KStore; rw [ite_eq_left hl_ge2]; exact (zero_le_one.trans (G.hK_ge1 _ hl_ge2 hl_le))
    have hbt : G.KStore (cfg.L_f - k) * G.babaiTail (cfg.L_f - k) ≤ (118 / 100 : ℝ) * tail :=
      mul_le_mul hKS (htail_le _ (by omega) hl_le) (G.hbabai_nn _ (by omega) hl_le) (by norm_num)
    by_cases h3 : 3 ≤ cfg.L_f - k
    · simp only [h3, ↓reduceIte, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
      have hrew : (2 * ((babaiUnit100 cfg.L_f k : ℝ) + 118) / 100) * tail =
          2 * (((babaiUnit100 cfg.L_f k : ℝ) / 100) * tail + (118 / 100 : ℝ) * tail) := by ring
      rw [hrew]; linarith only [ihk, hbt]
    · simp only [h3, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have hrew : ((3 * (babaiUnit100 cfg.L_f k : ℝ) + 2 * 118) / 100) * tail =
          3 * (((babaiUnit100 cfg.L_f k : ℝ) / 100) * tail) + 2 * ((118 / 100 : ℝ) * tail) := by ring
      rw [hrew]; linarith only [ihk, hbt]

/-- Universal Babai store-failure bound `G.babaiBound ≤ 6 / 10^6` across ALL 26 dims `40 ≤ m ≤ 65`! -/
theorem babaiBound_le_6e_6 {cfg : TowerConfig} {sb : Nat}
    {isShort : (Fin cfg.m → Int) → Bool} (G : GoodTowerData cfg sb isShort)
    {isHeavy : Bool} (hm40 : 40 ≤ cfg.m) (hm65 : cfg.m ≤ 65)
    (hLf : cfg.L_f = towerLevels isHeavy)
    (hwarm2 : cfg.warm2 = towerWarmupDraws cfg.m isHeavy 2)
    (hdesc : ∀ l, 1 ≤ l → l ≤ cfg.L_f → (cfg.desc l).a = (towerLevelDesc cfg.m isHeavy l).a)
    (hn1 : cfg.n1Outer * cfg.n1Inner ≤ opt5CMaxN1 cfg.m isHeavy)
    (htail_le : ∀ l, 1 ≤ l → l ≤ cfg.L_f → G.babaiTail l ≤ Real.sqrt ((86 / 1000 : ℝ) ^ cfg.m))
    (hK_le : ∀ l, 2 ≤ l → l ≤ cfg.L_f → G.K l ≤ 118 / 100)
    (halpha_le : G.alpha ≤ 14) :
    G.babaiBound ≤ 6 / 10 ^ 6 := by
  set tail : ℝ := Real.sqrt ((86 / 1000 : ℝ) ^ cfg.m)
  have htail_nn : 0 ≤ tail := Real.sqrt_nonneg _
  have hLf4 := G.hValid.hLf4
  have hbu : ∀ lvl, 2 ≤ lvl →
      G.babaiUnit lvl ≤ ((if cfg.L_f < lvl then 0 else babaiUnit100 cfg.L_f (cfg.L_f + 1 - lvl) : Nat) : ℝ) / 100 * tail := by
    intro lvl hl2
    unfold GoodTowerData.babaiUnit
    by_cases hlt : cfg.L_f < lvl
    · simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_div, zero_mul, le_refl]
    · simp only [hlt, ↓reduceIte]
      exact babaiUnit_le_babaiUnit100 G htail_le hK_le (cfg.L_f + 1 - lvl) (by omega)
  have hKS_le : ∀ l, 2 ≤ l → l ≤ cfg.L_f → G.KStore l * G.babaiTail l ≤ (118 / 100 : ℝ) * tail := fun l hl2 hlL => by
    unfold GoodTowerData.KStore; rw [ite_eq_left hl2]
    exact mul_le_mul (hK_le l hl2 hlL) (htail_le l (by omega) hlL) (G.hbabai_nn l (by omega) hlL) (by norm_num)
  have hKS1_le : G.KStore 1 * G.babaiTail 1 ≤ (1400 / 100 : ℝ) * tail := by
    unfold GoodTowerData.KStore; rw [ite_eq_right (by decide : ¬(2 ≤ 1))]
    exact mul_le_mul (by linarith only [halpha_le]) (htail_le 1 le_rfl (by omega)) (G.hbabai_nn 1 le_rfl (by omega)) (by norm_num)
  set bu : Nat → Nat := fun lvl => if cfg.L_f < lvl then 0 else babaiUnit100 cfg.L_f (cfg.L_f + 1 - lvl)
  -- Express `sumHi` as a `Finset.sum` over `Icc 3 cfg.L_f`
  have hfold_eq : ∀ (n : Nat) (init : Nat) (f : Nat → Nat),
      (List.range n).foldl (fun acc i => acc + f i) init = init + ∑ i ∈ Finset.range n, f i := by
    intro n; induction n with
    | zero => intro init f; simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
    | succ n ih =>
      intro init f
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.sum_range_succ, Nat.add_assoc]
  have hsumHi_eq : ∑ j ∈ Finset.Icc 3 cfg.L_f, 2 ^ (cfg.desc j).a * (bu (j + 1) + 118) =
      (List.range (cfg.L_f - 2)).foldl (fun acc i =>
        let j := i + 3
        acc + 2 ^ (towerLevelDesc cfg.m isHeavy j).a * (bu (j + 1) + 118)) 0 := by
    rw [hfold_eq, Nat.zero_add]
    refine Finset.sum_bij (fun j _ => j - 3) (fun j hj => ?_) (fun j1 hj1 j2 hj2 heq => ?_)
      (fun i hi => ?_) (fun j hj => ?_)
    · have ⟨h3, hL⟩ := Finset.mem_Icc.mp hj; exact Finset.mem_range.mpr (by omega)
    · have ⟨h31, _⟩ := Finset.mem_Icc.mp hj1; have ⟨h32, _⟩ := Finset.mem_Icc.mp hj2; omega
    · have hiL := Finset.mem_range.mp hi
      exact ⟨i + 3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · have ⟨h3, hL⟩ := Finset.mem_Icc.mp hj
      rw [show j - 3 + 3 = j by omega, hdesc j (by omega) hL]
  have hhi_le : (∑ j ∈ Finset.Icc 3 cfg.L_f,
        ((2 ^ (cfg.desc j).a : ℕ) : ℝ) * (G.babaiUnit (j + 1) + G.KStore j * G.babaiTail j)) ≤
      ((∑ j ∈ Finset.Icc 3 cfg.L_f, 2 ^ (cfg.desc j).a * (bu (j + 1) + 118) : Nat) : ℝ) / 100 * tail := by
    rw [Nat.cast_sum, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have ⟨h3, hL⟩ := Finset.mem_Icc.mp hj
    have h1 := add_le_add (hbu (j + 1) (by omega)) (hKS_le j (by omega) hL)
    have hrew : ((2 ^ (cfg.desc j).a * (bu (j + 1) + 118) : Nat) : ℝ) / 100 * tail =
        ((2 ^ (cfg.desc j).a : Nat) : ℝ) * (((bu (j + 1) : ℝ) / 100) * tail + (118 / 100 : ℝ) * tail) := by
      push_cast; ring
    rw [hrew]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have hbound1 : G.babaiBound ≤ ((babaiCoeff100 cfg.m isHeavy : ℝ) / 100) * tail := by
    unfold GoodTowerData.babaiBound
    have hw_le : (cfg.warm2 : ℝ) * (G.babaiUnit 3 + G.KStore 2 * G.babaiTail 2) ≤
        ((cfg.warm2 * (bu 3 + 118) : Nat) : ℝ) / 100 * tail := by
      have h1 := add_le_add (hbu 3 (by decide)) (hKS_le 2 le_rfl (by omega))
      have hrew : ((cfg.warm2 * (bu 3 + 118) : Nat) : ℝ) / 100 * tail =
          (cfg.warm2 : ℝ) * (((bu 3 : ℝ) / 100) * tail + (118 / 100 : ℝ) * tail) := by push_cast; ring
      rw [hrew]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have hn1_le : ((cfg.n1Outer * cfg.n1Inner : ℕ) : ℝ) * (G.babaiUnit 2 + G.KStore 1 * G.babaiTail 1) ≤
        ((opt5CMaxN1 cfg.m isHeavy * (bu 2 + 1400) : Nat) : ℝ) / 100 * tail := by
      have h1 := add_le_add (hbu 2 le_rfl) hKS1_le
      have hrew : ((opt5CMaxN1 cfg.m isHeavy * (bu 2 + 1400) : Nat) : ℝ) / 100 * tail =
          (opt5CMaxN1 cfg.m isHeavy : ℝ) *
            (((bu 2 : ℝ) / 100) * tail + (1400 / 100 : ℝ) * tail) := by push_cast; ring
      rw [hrew]
      exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hn1) (by positivity))
    have hcoeff_eq : babaiCoeff100 cfg.m isHeavy =
        cfg.warm2 * (bu 3 + 118) +
        opt5CMaxN1 cfg.m isHeavy * (bu 2 + 1400) +
        ∑ j ∈ Finset.Icc 3 cfg.L_f, 2 ^ (cfg.desc j).a * (bu (j + 1) + 118) := by
      rw [hsumHi_eq]; unfold babaiCoeff100; rw [← hLf, ← hwarm2]
    rw [hcoeff_eq]
    have hrew : (((cfg.warm2 * (bu 3 + 118) +
          opt5CMaxN1 cfg.m isHeavy * (bu 2 + 1400) +
          ∑ j ∈ Finset.Icc 3 cfg.L_f, 2 ^ (cfg.desc j).a * (bu (j + 1) + 118) : Nat) : ℝ) / 100) * tail =
        ((cfg.warm2 * (bu 3 + 118) : Nat) : ℝ) / 100 * tail +
        ((opt5CMaxN1 cfg.m isHeavy * (bu 2 + 1400) : Nat) : ℝ) / 100 * tail +
        ((∑ j ∈ Finset.Icc 3 cfg.L_f, 2 ^ (cfg.desc j).a * (bu (j + 1) + 118) : Nat) : ℝ) / 100 * tail := by
      push_cast; ring
    rw [hrew]
    exact add_le_add (add_le_add hw_le hn1_le) hhi_le
  refine hbound1.trans ?_
  have hchk := babaiCoeff100_check_all ⟨cfg.m - 40, by omega⟩ isHeavy
  simp only [show 40 + (cfg.m - 40) = cfg.m by omega] at hchk
  have hsq : (((babaiCoeff100 cfg.m isHeavy : ℝ) / 100) * tail) ^ 2 ≤ (6 / 10 ^ 6 : ℝ) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), div_pow]
    have hR : ((babaiCoeff100 cfg.m isHeavy : ℝ) ^ 2 * (86 : ℝ) ^ cfg.m * (10 : ℝ) ^ 12) ≤
        36 * (100 : ℝ) ^ 2 * (1000 : ℝ) ^ cfg.m := by exact_mod_cast hchk
    rw [show (babaiCoeff100 cfg.m isHeavy : ℝ) ^ 2 / 100 ^ 2 * (86 ^ cfg.m / 1000 ^ cfg.m) =
          ((babaiCoeff100 cfg.m isHeavy : ℝ) ^ 2 * 86 ^ cfg.m * 10 ^ 12) / (100 ^ 2 * 1000 ^ cfg.m * 10 ^ 12) by
          field_simp,
        show (6 / 10 ^ 6 : ℝ) ^ 2 = (36 * 100 ^ 2 * 1000 ^ cfg.m) / (100 ^ 2 * 1000 ^ cfg.m * 10 ^ 12) by
          field_simp; norm_num]
    exact div_le_div_of_nonneg_right hR (by positivity)
  nlinarith [hsq, show (0 : ℝ) ≤ ((babaiCoeff100 cfg.m isHeavy : ℝ) / 100) * tail by positivity]

/-- Kernel check for the universal per-dimension FIFO-2 warmup bound:
with `eden2 ≤ (K2_cap - 1)/(K2_cap + 1) + t2(m, isHeavy)` and `K2 ≤ K2_cap`,
the warmup exponent `X` satisfies `23/10 * 2^{a_2} * (1 / (1 + X/32)^32) ≤ 1 / 10^6` across ALL 26 dims! -/
def warmupT2Up10k (m : Nat) (isHeavy : Bool) : Nat :=
  let d1 := towerLevelDesc m isHeavy 1
  let c0 := m - d1.loBits
  let chiNum := if isHeavy then chiHeavy1Fifo m else chiLight1Fifo m
  let num := 2 ^ c0 * 1000 ^ m * 4000 * 10000
  let den := chiNum ^ m
  (num + den - 1) / den + 1

theorem primEValNat_1_1_le_warmupT2Up10k {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (isHeavy : Bool) {e0_e9 d2_e9 : Nat} (he0 : e0_e9 ≤ FP_SCALE) :
    let chiNum := if isHeavy then chiHeavy1Fifo m else chiLight1Fifo m
    (primEValNat m isHeavy chiNum e0_e9 d2_e9 1 1 : ℝ) / (FP_SCALE : ℝ) ≤
      (warmupT2Up10k m isHeavy : ℝ) / 10000 := by
  intro chiNum
  have hcs0 : (towerLevelDesc m isHeavy 1).cShift = 0 := by
    have hall : ∀ idx : Fin 26, ∀ ih : Bool, (towerLevelDesc (40 + idx.val) ih 1).cShift = 0 := by decide
    have h := hall ⟨m - 40, by omega⟩ isHeavy
    simpa only [show 40 + (m - 40) = m by omega] using h
  have hchi_pos : 0 < chiNum := by
    cases isHeavy
    · exact lt_of_lt_of_le (by decide) (validChiNum_ge_1415 (chiLight1Fifo_valid hm40 hm65))
    · exact lt_of_lt_of_le (by decide) (validChiNum_ge_1415 (chiHeavy1Fifo_valid hm40 hm65))
  have hpe : primEValNat m isHeavy chiNum e0_e9 d2_e9 1 1 =
      (2 ^ (m - (towerLevelDesc m isHeavy 1).loBits) * 1000 ^ m * (FP_SCALE + e0_e9) * FP_SCALE +
        chiNum ^ m * 500000 - 1) / (chiNum ^ m * 500000) := by
    unfold primEValNat; dsimp only; rw [hcs0]; rfl
  rw [hpe]
  set c0 := m - (towerLevelDesc m isHeavy 1).loBits
  have hden_pos : 0 < chiNum ^ m * 500000 := Nat.mul_pos (pow_pos hchi_pos m) (by decide)
  have hnat_le : (2 ^ c0 * 1000 ^ m * (FP_SCALE + e0_e9) * FP_SCALE + chiNum ^ m * 500000 - 1) / (chiNum ^ m * 500000) ≤
      (2 ^ c0 * 1000 ^ m * 4000 * FP_SCALE) / (chiNum ^ m) + 1 := by
    have h1 : 2 ^ c0 * 1000 ^ m * (FP_SCALE + e0_e9) * FP_SCALE ≤ 2 ^ c0 * 1000 ^ m * 4000 * FP_SCALE * 500000 := by
      unfold FP_SCALE at he0 ⊢
      have h2 : FP_SCALE + e0_e9 ≤ 2 * 10 ^ 9 := by unfold FP_SCALE; omega
      calc 2 ^ c0 * 1000 ^ m * (10 ^ 9 + e0_e9) * 10 ^ 9
          ≤ 2 ^ c0 * 1000 ^ m * (2 * 10 ^ 9) * 10 ^ 9 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = 2 ^ c0 * 1000 ^ m * 4000 * 10 ^ 9 * 500000 := by ring
    have hdiv_le := Nat.div_le_div_right (c := chiNum ^ m * 500000) (show 2 ^ c0 * 1000 ^ m * (FP_SCALE + e0_e9) * FP_SCALE + chiNum ^ m * 500000 - 1 ≤
      2 ^ c0 * 1000 ^ m * 4000 * FP_SCALE * 500000 + chiNum ^ m * 500000 by omega)
    refine hdiv_le.trans ?_
    rw [Nat.add_div_right _ hden_pos, Nat.mul_div_mul_right _ _ (by decide : 0 < 500000)]
  have hR1 : (((2 ^ c0 * 1000 ^ m * (FP_SCALE + e0_e9) * FP_SCALE + chiNum ^ m * 500000 - 1) / (chiNum ^ m * 500000) : Nat) : ℝ) / (FP_SCALE : ℝ) ≤
      ((2 ^ c0 * 1000 ^ m * 4000 : ℝ) / (chiNum : ℝ) ^ m) + 1 / (FP_SCALE : ℝ) := by
    have hR := (Nat.cast_le (α := ℝ)).mpr hnat_le
    have hfl : (((2 ^ c0 * 1000 ^ m * 4000 * FP_SCALE) / (chiNum ^ m) : Nat) : ℝ) ≤
        ((2 ^ c0 * 1000 ^ m * 4000 * FP_SCALE : Nat) : ℝ) / ((chiNum ^ m : Nat) : ℝ) :=
      Nat.cast_div_le
    have hFP : (0 : ℝ) < (FP_SCALE : ℝ) := by unfold FP_SCALE; positivity
    rw [div_le_iff₀ hFP]
    push_cast at hR hfl ⊢
    have hrew : ((2 ^ c0 * 1000 ^ m * 4000 : ℝ) / (chiNum : ℝ) ^ m + 1 / (FP_SCALE : ℝ)) * (FP_SCALE : ℝ) =
        (2 ^ c0 * 1000 ^ m * 4000 * (FP_SCALE : ℝ)) / (chiNum : ℝ) ^ m + 1 := by field_simp [hFP.ne']
    rw [hrew]; linarith only [hR, hfl]
  refine hR1.trans ?_
  have hceil : 2 ^ c0 * 1000 ^ m * 4000 * 10000 ≤
      ((2 ^ c0 * 1000 ^ m * 4000 * 10000 + chiNum ^ m - 1) / chiNum ^ m) * chiNum ^ m := by
    have hdm := Nat.div_add_mod (2 ^ c0 * 1000 ^ m * 4000 * 10000 + chiNum ^ m - 1) (chiNum ^ m)
    have hml := Nat.mod_lt (2 ^ c0 * 1000 ^ m * 4000 * 10000 + chiNum ^ m - 1) (pow_pos hchi_pos m)
    rw [Nat.mul_comm] at hdm; omega
  have hR2 : ((2 ^ c0 * 1000 ^ m * 4000 : ℝ) / (chiNum : ℝ) ^ m) ≤
      (((2 ^ c0 * 1000 ^ m * 4000 * 10000 + chiNum ^ m - 1) / chiNum ^ m : Nat) : ℝ) / 10000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hRc : ((2 ^ c0 * 1000 ^ m * 4000 * 10000 : Nat) : ℝ) ≤
        ((((2 ^ c0 * 1000 ^ m * 4000 * 10000 + chiNum ^ m - 1) / chiNum ^ m) * chiNum ^ m : Nat) : ℝ) := by
      exact_mod_cast hceil
    push_cast at hRc; linarith only [hRc]
  unfold warmupT2Up10k; dsimp only [c0, chiNum] at hR2 ⊢
  rw [Nat.cast_add, Nat.cast_one, add_div]
  have h1 : (1 : ℝ) / (FP_SCALE : ℝ) ≤ 1 / 10000 := by unfold FP_SCALE; norm_num
  linarith only [hR2, h1]

private def warmupExp100 (m : Nat) (isHeavy : Bool) : Nat :=
  let t2 := warmupT2Up10k m isHeavy
  let e1 := if isHeavy then 826 else 743
  let eden2 := e1 + t2
  let wf := towerWarmupFactor isHeavy
  -- `(1 - K2_cap^2/2) / K2_cap ≥ 2574/10000` (Heavy) or `2814/10000` (Light)
  let cK := if isHeavy then 2574 else 2814
  if eden2 < 10000 then
    (cK * (10000 - eden2) * wf) / (100 * (10000 + eden2))
  else 0

private theorem warmup_check_all :
    ∀ idx : Fin 26, ∀ isHeavy : Bool,
      let m := 40 + idx.val
      let a2 := (towerLevelDesc m isHeavy 2).a
      let X100 := warmupExp100 m isHeavy
      let B : Nat := 2 * 6400 * 6400
      warmupT2Up10k m isHeavy + (if isHeavy then 826 else 743) < 10000 ∧
      -- `(1 + (X/64) + (X/64)^2 / 2)^64 ≥ 23/10 * 2^{a_2} * 10^6` via exact `Nat` integer power!
      23 * 2 ^ a2 * 10 ^ 5 * B ^ 64 ≤ (B + 2 * 6400 * X100 + X100 * X100) ^ 64 := by
  decide

/-- Universal warmup term bound in `GoodTowerData.uf2Bound`: `≤ 1 / 10^6` across ALL 26 dims! -/
theorem warmup_term_le_1e_6 {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65) (isHeavy : Bool)
    {K2 eden2 : ℝ} (hK2_1 : 1 ≤ K2)
    (hK2_cap : K2 ≤ if isHeavy then 118 / 100 else 11605 / 10000)
    (heden2_0 : 0 ≤ eden2)
    (heden2_ub : eden2 ≤ (if isHeavy then 826 / 10000 else 743 / 10000) +
      (warmupT2Up10k m isHeavy : ℝ) / 10000) :
    let a2 := (towerLevelDesc m isHeavy 2).a
    let R2 := K2 ^ 2
    let lam2 := R2 / 2
    let qMin2 := ((1 - eden2) / (1 + eden2)) / ((2 ^ a2 : Nat) : ℝ)
    (lam2 / (1 - lam2)) * ((2 ^ a2 : Nat) : ℝ) *
      (1 - (1 - lam2) * (qMin2 / K2)) ^ (towerWarmupDraws m isHeavy 2) ≤ 1 / 10 ^ 6 := by
  intro a2 R2 lam2 qMin2
  have hchk := warmup_check_all ⟨m - 40, by omega⟩ isHeavy
  simp only [show 40 + (m - 40) = m by omega] at hchk
  have hK2_pos : 0 < K2 := lt_of_lt_of_le zero_lt_one hK2_1
  have hK2_118 : K2 ≤ 118 / 100 := by
    cases isHeavy <;> simp only [↓reduceIte, Bool.false_eq_true] at hK2_cap <;> linarith only [hK2_cap]
  have hlam2_ub : lam2 ≤ 6962 / 10000 := by
    dsimp only [lam2, R2]; nlinarith only [hK2_1, hK2_118]
  have hlam2_pos : 0 < lam2 := by dsimp only [lam2, R2]; positivity
  have h1ml_pos : 0 < 1 - lam2 := by linarith only [hlam2_ub]
  have hfac_le : lam2 / (1 - lam2) ≤ 23 / 10 := by
    rw [div_le_iff₀ h1ml_pos]; linarith only [hlam2_ub]
  -- Lower bound `(1 - lam2) / K2 ≥ cK / 10000`
  set cK : Nat := if isHeavy then 2574 else 2814
  have hcK_le : (cK : ℝ) / 10000 ≤ (1 - lam2) / K2 := by
    rw [div_le_div_iff₀ (by norm_num) hK2_pos]
    dsimp only [lam2, R2, cK]
    cases isHeavy <;> simp only [↓reduceIte, Bool.false_eq_true] at hK2_cap ⊢ <;> nlinarith only [hK2_1, hK2_cap]
  -- Lower bound `(1 - eden2) / (1 + eden2) ≥ (10000 - eTot) / (10000 + eTot)`
  set eTot : Nat := (if isHeavy then 826 else 743) + warmupT2Up10k m isHeavy
  have heTot_lt : eTot < 10000 := by dsimp only [eTot]; omega
  have heden2_le_eTot : eden2 ≤ (eTot : ℝ) / 10000 := by
    dsimp only [eTot]; push_cast
    cases isHeavy <;> simp only [↓reduceIte, Bool.false_eq_true] at heden2_ub ⊢ <;> linarith only [heden2_ub]
  have heden2_lt1 : eden2 < 1 := lt_of_le_of_lt heden2_le_eTot (by
    rw [div_lt_one (by norm_num)]; exact_mod_cast heTot_lt)
  have hrat_ge : ((10000 - eTot : Nat) : ℝ) / ((10000 + eTot : Nat) : ℝ) ≤ (1 - eden2) / (1 + eden2) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith only [heden2_0]), Nat.cast_sub heTot_lt.le]
    push_cast; nlinarith only [heden2_le_eTot]
  -- Lower bound exponent `X := (1 - lam2) * (qMin2 / K2) * warm2 ≥ warmupExp100 / 100`
  have hwarm_eq : towerWarmupDraws m isHeavy 2 = towerWarmupFactor isHeavy * 2 ^ a2 := rfl
  have h2a_pos : (0 : ℝ) < ((2 ^ a2 : Nat) : ℝ) := by positivity
  set X : ℝ := (1 - lam2) * (qMin2 / K2) * (towerWarmupDraws m isHeavy 2 : ℝ)
  have hX_eq : X = ((1 - lam2) / K2) * ((1 - eden2) / (1 + eden2)) * (towerWarmupFactor isHeavy : ℝ) := by
    dsimp only [X, qMin2]; rw [hwarm_eq, Nat.cast_mul]; field_simp [h2a_pos.ne', hK2_pos.ne']
  have hX_ge : (warmupExp100 m isHeavy : ℝ) / 100 ≤ X := by
    rw [hX_eq]
    have hX100_eq : warmupExp100 m isHeavy = (cK * (10000 - eTot) * towerWarmupFactor isHeavy) / (100 * (10000 + eTot)) := by
      unfold warmupExp100; dsimp only [cK, eTot]; rw [ite_eq_left heTot_lt]
    have hfl : (warmupExp100 m isHeavy : ℝ) * (100 * (10000 + eTot : Nat) : ℝ) ≤
        (cK : ℝ) * ((10000 - eTot : Nat) : ℝ) * (towerWarmupFactor isHeavy : ℝ) := by
      have hnat : warmupExp100 m isHeavy * (100 * (10000 + eTot)) ≤ cK * (10000 - eTot) * towerWarmupFactor isHeavy := by
        rw [hX100_eq]; exact Nat.div_mul_le_self _ _
      exact_mod_cast hnat
    have h1 : (warmupExp100 m isHeavy : ℝ) / 100 ≤
        ((cK : ℝ) / 10000) * (((10000 - eTot : Nat) : ℝ) / ((10000 + eTot : Nat) : ℝ)) * (towerWarmupFactor isHeavy : ℝ) := by
      rw [show ((cK : ℝ) / 10000) * (((10000 - eTot : Nat) : ℝ) / ((10000 + eTot : Nat) : ℝ)) * (towerWarmupFactor isHeavy : ℝ) =
            ((cK : ℝ) * ((10000 - eTot : Nat) : ℝ) * (towerWarmupFactor isHeavy : ℝ)) / (100 * (100 * ((10000 + eTot : Nat) : ℝ))) by ring,
          div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [hfl]
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul hcK_le hrat_ge (by positivity) (by positivity)) (Nat.cast_nonneg _))
  -- Apply `1 - y ≤ exp(-y)` and `exp(X) ≥ (1 + X/32)^32`!
  set y : ℝ := (1 - lam2) * (qMin2 / K2)
  have hy_nn : 0 ≤ y := by
    dsimp only [y, qMin2]; exact mul_nonneg h1ml_pos.le (div_nonneg (div_nonneg (div_nonneg (by linarith only [heden2_lt1]) (by linarith only [heden2_0])) h2a_pos.le) hK2_pos.le)
  have hy_le1 : y ≤ 1 := by
    dsimp only [y, qMin2]
    have h1 : (1 - eden2) / (1 + eden2) ≤ 1 := (div_le_one (by linarith only [heden2_0])).mpr (by linarith only [heden2_0])
    have h2 : ((1 - eden2) / (1 + eden2)) / ((2 ^ a2 : Nat) : ℝ) ≤ 1 :=
      (div_le_one h2a_pos).mpr (h1.trans (by exact_mod_cast Nat.one_le_two_pow))
    have h3 : (((1 - eden2) / (1 + eden2)) / ((2 ^ a2 : Nat) : ℝ)) / K2 ≤ 1 :=
      (div_le_one hK2_pos).mpr (h2.trans hK2_1)
    exact (mul_le_of_le_one_right (by linarith only [hlam2_ub]) h3).trans (by linarith only [hlam2_pos])
  have hpow_le : (1 - y) ^ towerWarmupDraws m isHeavy 2 ≤ Real.exp (-X) := by
    calc (1 - y) ^ towerWarmupDraws m isHeavy 2
        ≤ (Real.exp (-y)) ^ towerWarmupDraws m isHeavy 2 :=
          pow_le_pow_left₀ (by linarith only [hy_le1]) (by linarith only [Real.add_one_le_exp (-y)]) _
      _ = Real.exp (-X) := by rw [← Real.exp_nat_mul]; congr 1; dsimp only [X, y]; ring
  set B : Nat := 2 * 6400 * 6400
  set N64 : Nat := B + 2 * 6400 * warmupExp100 m isHeavy + warmupExp100 m isHeavy * warmupExp100 m isHeavy
  have hB_pos : (0 : ℝ) < (B : ℝ) := by dsimp only [B]; norm_num
  have hN64_pos : (0 : ℝ) < (N64 : ℝ) := by dsimp only [N64, B]; positivity
  have hexp_inv : Real.exp (-X) ≤ ((B : ℝ) / (N64 : ℝ)) ^ 64 := by
    have hX64_nn : 0 ≤ X / 64 := div_nonneg (le_trans (by positivity) hX_ge) (by norm_num)
    have hsum3 : (∑ i ∈ Finset.range 3, (X / 64) ^ i / (i.factorial : ℝ)) ≤ Real.exp (X / 64) :=
      Real.sum_le_exp_of_nonneg hX64_nn 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, div_one, pow_one, zero_add] at hsum3
    have hstep : (warmupExp100 m isHeavy : ℝ) / 6400 ≤ X / 64 := by linarith only [hX_ge]
    have hsq : ((warmupExp100 m isHeavy : ℝ) / 6400) ^ 2 ≤ (X / 64) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hstep 2
    have h1 : (N64 : ℝ) / (B : ℝ) ≤ Real.exp (X / 64) := by
      have hrew : (N64 : ℝ) / (B : ℝ) =
          1 + (warmupExp100 m isHeavy : ℝ) / 6400 + ((warmupExp100 m isHeavy : ℝ) / 6400) ^ 2 / 2 := by
        dsimp only [N64, B]; push_cast; ring
      rw [hrew]; linarith only [hstep, hsq, hsum3]
    have h64 : ((N64 : ℝ) / (B : ℝ)) ^ 64 ≤ Real.exp X := by
      calc ((N64 : ℝ) / (B : ℝ)) ^ 64
          ≤ (Real.exp (X / 64)) ^ 64 := pow_le_pow_left₀ (by positivity) h1 64
        _ = Real.exp X := by rw [← Real.exp_nat_mul]; congr 1; ring
    rw [Real.exp_neg]
    have hinv := inv_anti₀ (by positivity) h64
    rwa [← inv_pow, inv_div] at hinv
  have hnum : (23 / 10 : ℝ) * ((2 ^ a2 : Nat) : ℝ) * ((B : ℝ) / (N64 : ℝ)) ^ 64 ≤ 1 / 10 ^ 6 := by
    rw [div_pow]
    have hR : (23 : ℝ) * ((2 ^ a2 : Nat) : ℝ) * (10 ^ 5 : ℝ) * (B : ℝ) ^ 64 ≤ (N64 : ℝ) ^ 64 := by
      have hnat : 23 * 2 ^ a2 * 10 ^ 5 * B ^ 64 ≤ N64 ^ 64 := hchk.2
      have hR' : ((23 * 2 ^ a2 * 10 ^ 5 * B ^ 64 : Nat) : ℝ) ≤ ((N64 ^ 64 : Nat) : ℝ) := by
        exact_mod_cast hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hR'
    rw [show (23 / 10 : ℝ) * ((2 ^ a2 : Nat) : ℝ) * ((B : ℝ) ^ 64 / (N64 : ℝ) ^ 64) =
          (23 * ((2 ^ a2 : Nat) : ℝ) * 10 ^ 5 * (B : ℝ) ^ 64) / (10 ^ 6 * (N64 : ℝ) ^ 64) by
          field_simp,
        div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hR]
  calc (lam2 / (1 - lam2)) * ((2 ^ a2 : Nat) : ℝ) * (1 - y) ^ towerWarmupDraws m isHeavy 2
      ≤ (23 / 10 : ℝ) * ((2 ^ a2 : Nat) : ℝ) * ((B : ℝ) / (N64 : ℝ)) ^ 64 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hfac_le h2a_pos.le) (hpow_le.trans hexp_inv)
          (pow_nonneg (by linarith only [hy_le1]) _) (by positivity)
    _ ≤ 1 / 10 ^ 6 := hnum

/-- Universal Klein `2^{-126}` truncation tail bound: `towerRunMaxKleinCalls * 2^{-126} ≤ 1 / 10^6`. -/
theorem klein_tail_le_1e_6 {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    {Ncalls : Nat} (hN : Ncalls ≤ (dimParams m).tCap) :
    (Ncalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ) ≤ 1 / 10 ^ 6 := by
  have htcap_le : ∀ idx : Fin 26, (dimParams (40 + idx.val)).tCap ≤ 10 ^ 28 := by decide
  have htc := htcap_le ⟨m - 40, by omega⟩
  simp only [show 40 + (m - 40) = m by omega] at htc
  have hNR : (Ncalls : ℝ) ≤ (10 : ℝ) ^ 28 := by exact_mod_cast (hN.trans htc)
  calc (Ncalls : ℝ) * (2 : ℝ) ^ (-126 : ℤ)
      ≤ (10 : ℝ) ^ 28 * (2 : ℝ) ^ (-126 : ℤ) := mul_le_mul_of_nonneg_right hNR (by positivity)
    _ ≤ 1 / 10 ^ 6 := by norm_num

end Submission.Tower
