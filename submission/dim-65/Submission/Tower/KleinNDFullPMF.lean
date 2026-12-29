import Submission.Tower.TowerMartingales

/-!
# Untruncated `kleinNDFullPMF` & Finite-Fuel `kleinNDModel` Coupling (`KleinNDFullPMF`)

Connects the finite-fuel discrete `ProbComp` sampler `kleinNDModel` (`Submission.Klein`) to an
untruncated Mathlib `PMF (Fin d → ℤ)` (`KleinNDParamValid.fullPMF`) with **global** two-sided
`DensityRatioBound` against the exact discrete Gaussian `gsGaussianWeight r mu s_top` AND
`≤ 2^{-126}` expectation discrepancy:
1. **`actual1DAccWeight`, `bv64_actual1D_sum_eq`, `klein1DModel_expect_le`:**
   Exact fiberwise identity and finite-fuel expectation bound for `klein1DModel`.
2. **`klein1DFullWeight_bounds`, `klein1DFullPMF`, `ideal1DGaussPMF`:**
   Handles exported `σ_eff ≈ σ_exact` (`|σ_eff^{-2} - σ_exact^{-2}| ≤ 2^{-60} σ_eff^{-2}`)
   with `exp(±0.59 · 2^{-40})` pointwise ratio and `≤ 2^{-135}` tail discrepancy.
3. **Full `d`-Dimensional `KleinNDParamValid.{stepPMF, loopPMF, fullPMF}`:**
   - `fullPMF_densityRatio`: `DensityRatioBound ... (((1 + 21 / 10^8) / (1 - 21 / 10^8)) ^ d)`
     (`klein_K_top_le`: `≤ 10001 / 10000` for all `d ≤ 65`).
   - `kleinNDModel_none_q_lt5`: `r.1 = none → r.2 < 5` deterministically on 100% of tapes.
   - `kleinNDModel_safeExp_le`:
     `topLintegral (kleinNDModel ...) (none => 0 | some ws => f ws) ≤ pmfExp (fullPMF.map shift) f + 2^{-126}`.

Zero `sorry`, zero `native_decide`, zero bare `by simp`, zero bare `linarith`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Submission.Tower

open scoped BigOperators ENNReal
open MeasureTheory OracleComp SampleableType
open Submission.Klein Submission.Math.ChebyshevCap Submission.Math.Klein1D
open Submission.Math.KleinND Submission.Math.GaussianPoisson Submission.Math.TowerDistortion

-- =====================================================================
-- Section 1: Exact Finite-Fuel `klein1DModel` Expectation Bound
-- =====================================================================

/-- Exact finite-precision 1D acceptance weight on proposal index `x = (sBit, G, r)`. -/
noncomputable def actual1DAccWeight (σ : ℝ) (m_j cMax_fp c_fp : ℕ)
    (x : Bool × ℕ × Fin (2 ^ m_j)) : ℝ :=
  if x.2.1 ≤ 23 ∧ quantExp σ m_j cMax_fp c_fp x.1 x.2.1 x.2.2 < 96 then
    proposalProb m_j x.2.1 * actualExpAcc (quantExp σ m_j cMax_fp c_fp x.1 x.2.1 x.2.2)
  else 0

theorem actual1DAccWeight_nonneg (σ : ℝ) (m_j cMax_fp c_fp : ℕ)
    (x : Bool × ℕ × Fin (2 ^ m_j)) : 0 ≤ actual1DAccWeight σ m_j cMax_fp c_fp x := by
  unfold actual1DAccWeight; split_ifs
  · exact mul_nonneg (by unfold proposalProb; positivity) (actualExpAcc_bounds _).1
  · exact le_rfl

/-- Exact fiberwise identity connecting the `(BitVec 64)^2` proposal average to `actual1DAccWeight`. -/
theorem bv64_actual1D_sum_eq {p : KleinCoordParam} {σ : ℝ} (hσ : (23 / 10 : ℝ) ≤ σ)
    {c_fp : ℕ} (hcfp : c_fp < 2 ^ 46)
    (hinv : p.invSig2 = Nat.floor ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104))
    (hcMax : Nat.ceil (cMaxOf (alphaOf σ p.m_j) * (2 : ℝ) ^ 64) + 2 ≤ p.cMaxFp.toNat)
    (z_base : ℤ) (g : ℤ → ℝ) :
    (∑ w0 : BitVec 64, ∑ w2 : BitVec 64,
      if w0.toNat % 2 ^ 24 ≠ 0 ∧ (kleinProposalEval p c_fp z_base w0 w2).eInt < 96 then
        rEProb ^ (kleinProposalEval p c_fp z_base w0 w2).eInt *
          vnAccProb (((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64) *
          g (kleinProposalEval p c_fp z_base w0 w2).zCand
      else 0) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) =
    ∑' z : ℤ, actual1DAccWeight σ p.m_j p.cMaxFp.toNat c_fp ((pow2GeomIndex p.m_j).symm (z - z_base)) * g z := by
  let S : Finset (Bool × ℕ × Fin (2 ^ p.m_j)) := Finset.univ ×ˢ (Finset.range 24 ×ˢ Finset.univ)
  have htsum_eq : (∑' z : ℤ, actual1DAccWeight σ p.m_j p.cMaxFp.toNat c_fp ((pow2GeomIndex p.m_j).symm (z - z_base)) * g z) =
      ∑ G ∈ Finset.range 24, ∑ sBit : Bool, ∑ r : Fin (2 ^ p.m_j),
        actual1DAccWeight σ p.m_j p.cMaxFp.toNat c_fp (sBit, G, r) * g (z_base + pow2GeomIndex p.m_j (sBit, G, r)) := by
    let e : (Bool × ℕ × Fin (2 ^ p.m_j)) ≃ ℤ :=
      (pow2GeomIndex p.m_j).trans (Equiv.addLeft z_base)
    have hreind : (∑' z : ℤ, actual1DAccWeight σ p.m_j p.cMaxFp.toNat c_fp ((pow2GeomIndex p.m_j).symm (z - z_base)) * g z) =
        ∑' x : Bool × ℕ × Fin (2 ^ p.m_j), actual1DAccWeight σ p.m_j p.cMaxFp.toNat c_fp x * g (e x) := by
      rw [← Equiv.tsum_eq e]
      refine tsum_congr fun x => ?_
      have hsub : e x - z_base = pow2GeomIndex p.m_j x := by
        change z_base + pow2GeomIndex p.m_j x - z_base = pow2GeomIndex p.m_j x; ring
      rw [hsub, Equiv.symm_apply_apply]
    rw [hreind, tsum_eq_sum (s := S) fun x hx => by
      have hgt : ¬(x.2.1 ≤ 23) := fun hle => hx (by simp only [S, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and, and_true]; omega)
      unfold actual1DAccWeight; simp only [hgt, false_and, ↓reduceIte, zero_mul]]
    dsimp only [S, e]; rw [Finset.sum_product]; simp_rw [Finset.sum_product]; rw [Finset.sum_comm]; rfl
  rw [htsum_eq]
  have h1 : (∑ w0 : BitVec 64, ∑ w2 : BitVec 64,
      if w0.toNat % 2 ^ 24 ≠ 0 ∧ (kleinProposalEval p c_fp z_base w0 w2).eInt < 96 then
        rEProb ^ (kleinProposalEval p c_fp z_base w0 w2).eInt *
          vnAccProb (((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64) *
          g (kleinProposalEval p c_fp z_base w0 w2).zCand
      else 0) =
      ∑ G ∈ Finset.range 24, ∑ w0 ∈ Finset.univ.filter (fun w : BitVec 64 => w.toNat % 2 ^ 24 ≠ 0 ∧ ctz24 w = G),
        ∑ sBit : Bool, ∑ r : Fin (2 ^ p.m_j),
          ∑ w2 ∈ Finset.univ.filter (fun w2 : BitVec 64 => decide (w2.toNat % 2 = 1) = sBit ∧ (w2.toNat / 2) % 2 ^ p.m_j = r.val),
            if quantExp σ p.m_j p.cMaxFp.toNat c_fp sBit G r < 96 then
              actualExpAcc (quantExp σ p.m_j p.cMaxFp.toNat c_fp sBit G r) * g (z_base + pow2GeomIndex p.m_j (sBit, G, r))
            else 0 := by
    rw [← Finset.sum_filter_of_ne (p := fun w : BitVec 64 => w.toNat % 2 ^ 24 ≠ 0) fun w0 _ hne h0 =>
          hne (Finset.sum_eq_zero fun _ _ => by simp only [h0, ne_eq, not_true_eq_false, false_and, ↓reduceIte]),
        ← Finset.sum_fiberwise_of_maps_to (g := ctz24) (t := Finset.range 24)
          fun w hw => Finset.mem_range.mpr (ctzNat_lt (Finset.mem_filter.mp hw).2)]
    refine Finset.sum_congr rfl fun G _ => ?_
    rw [show (Finset.univ.filter fun w : BitVec 64 => w.toNat % 2 ^ 24 ≠ 0).filter (fun w => ctz24 w = G) =
          Finset.univ.filter fun w : BitVec 64 => w.toNat % 2 ^ 24 ≠ 0 ∧ ctz24 w = G by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]]
    refine Finset.sum_congr rfl fun w0 hw0 => ?_
    have ⟨hw0_ne, hw0_G⟩ := (Finset.mem_filter.mp hw0).2
    let key : BitVec 64 → Bool × Fin (2 ^ p.m_j) := fun w2 =>
      (decide (w2.toNat % 2 = 1), ⟨(w2.toNat / 2) % 2 ^ p.m_j, Nat.mod_lt _ (by positivity)⟩)
    rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun sBit _ => Finset.sum_congr rfl fun r _ => ?_
    rw [show Finset.univ.filter (fun w2 : BitVec 64 => key w2 = (sBit, r)) =
          Finset.univ.filter (fun w2 : BitVec 64 => decide (w2.toNat % 2 = 1) = sBit ∧ (w2.toNat / 2) % 2 ^ p.m_j = r.val) by
        ext w2; simp only [Finset.mem_filter, Finset.mem_univ, true_and, key, Prod.mk.injEq, Fin.ext_iff]]
    refine Finset.sum_congr rfl fun w2 hw2 => ?_
    have ⟨hsb, hr⟩ := (Finset.mem_filter.mp hw2).2
    have hprop := kleinProposalEval_eq_quantExp hσ hcfp hinv hcMax z_base w0 w2 hw0_ne
    have hr_eq : (⟨(w2.toNat / 2) % 2 ^ p.m_j, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ p.m_j)) = r := Fin.ext hr
    have hGeq : (kleinProposalEval p c_fp z_base w0 w2).G = G := hw0_G
    have hSeq : (kleinProposalEval p c_fp z_base w0 w2).sBit = sBit := hsb
    have hz_eq : (kleinProposalEval p c_fp z_base w0 w2).zCand = z_base + pow2GeomIndex p.m_j (sBit, G, r) := by
      have hz := hprop.2.1; rw [hr_eq, hGeq, hSeq] at hz; exact hz
    have hq_eq : ((kleinProposalEval p c_fp z_base w0 w2).eInt : ℝ) +
        ((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64 =
        quantExp σ p.m_j p.cMaxFp.toNat c_fp sBit G r := by
      have hq := hprop.2.2; rw [hr_eq, hGeq, hSeq] at hq; exact hq
    have hp64 : (kleinProposalEval p c_fp z_base w0 w2).pFrac < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have hfrac0 : 0 ≤ ((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64 := by positivity
    have hfrac1 : ((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64 < 1 := by
      rw [div_lt_one (by positivity)]; exact_mod_cast hp64
    have hE_nn : 0 ≤ quantExp σ p.m_j p.cMaxFp.toNat c_fp sBit G r := by rw [← hq_eq]; positivity
    have hfl : Nat.floor (quantExp σ p.m_j p.cMaxFp.toNat c_fp sBit G r) = (kleinProposalEval p c_fp z_base w0 w2).eInt := by
      rw [Nat.floor_eq_iff hE_nn, ← hq_eq]; exact ⟨by linarith only [hfrac0], by linarith only [hfrac1]⟩
    have hact_eq : actualExpAcc (quantExp σ p.m_j p.cMaxFp.toNat c_fp sBit G r) =
        rEProb ^ (kleinProposalEval p c_fp z_base w0 w2).eInt *
          vnAccProb (((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64) := by
      unfold actualExpAcc; rw [max_eq_right hE_nn, hfl, ← hq_eq, add_sub_cancel_left]
    have hiff96 : (kleinProposalEval p c_fp z_base w0 w2).eInt < 96 ↔ quantExp σ p.m_j p.cMaxFp.toNat c_fp sBit G r < 96 := by
      rw [← hq_eq]
      exact ⟨fun hlt => by have h95 : ((kleinProposalEval p c_fp z_base w0 w2).eInt : ℝ) ≤ 95 := by exact_mod_cast (show _ ≤ 95 by omega)
                           linarith only [h95, hfrac1],
             fun hlt => by exact_mod_cast (show ((kleinProposalEval p c_fp z_base w0 w2).eInt : ℝ) < 96 by linarith only [hlt, hfrac0])⟩
    simp only [hw0_ne, ne_eq, not_false_eq_true, true_and, hiff96, hz_eq, hact_eq]
  rw [h1, Finset.sum_div]
  refine Finset.sum_congr rfl fun G hG => ?_
  rw [Finset.sum_const, ctz24_prob_card.2 G (Finset.mem_range.mp hG), nsmul_eq_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun sBit _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_const, w2_proposal_prob_card p.hm_j sBit r.isLt, nsmul_eq_mul]
  unfold actual1DAccWeight proposalProb
  have hG24 := Finset.mem_range.mp hG
  simp only [show G ≤ 23 by omega, true_and]
  split_ifs
  · have hpow_G : (2 : ℝ) ^ (63 - G) * (2 : ℝ) ^ (63 - p.m_j) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) =
        1 / (4 * (2 : ℝ) ^ p.m_j) * (1 / 2 : ℝ) ^ G := by
      have h1' : (2 : ℝ) ^ (63 - G) = (2 : ℝ) ^ 63 / (2 : ℝ) ^ G :=
        eq_div_of_mul_eq (by positivity) (by rw [← pow_add, show 63 - G + G = 63 by omega])
      have h2' : (2 : ℝ) ^ (63 - p.m_j) = (2 : ℝ) ^ 63 / (2 : ℝ) ^ p.m_j :=
        eq_div_of_mul_eq (by positivity) (by rw [← pow_add, show 63 - p.m_j + p.m_j = 63 by have := p.hm_j; omega])
      rw [h1', h2', one_div_pow, show (2 : ℝ) ^ 64 = 2 * (2 : ℝ) ^ 63 by norm_num]
      field_simp [(by positivity : (2 : ℝ) ^ 63 ≠ 0), (by positivity : (2 : ℝ) ^ G ≠ 0), (by positivity : (2 : ℝ) ^ p.m_j ≠ 0)]
      ring
    push_cast; rw [← mul_assoc, ← mul_assoc, mul_div_right_comm, mul_div_right_comm, hpow_G]
  · simp only [mul_zero, zero_div, zero_mul]

/-- Exact finite-fuel `klein1DModel` expectation upper bound against stationary `actual1DAccWeight / actual1DPAcc`. -/
theorem klein1DModel_expect_le {p : KleinCoordParam} {σ : ℝ} (hσ : (23 / 10 : ℝ) ≤ σ)
    {c_fp : ℕ} (hcfp : c_fp < 2 ^ 46)
    (hinv : p.invSig2 = Nat.floor ((Real.pi / σ ^ 2) * (2 : ℝ) ^ 104))
    (hα_lo : 1 / Real.sqrt 2 ≤ alphaOf σ p.m_j) (hα_hi : alphaOf σ p.m_j ≤ Real.sqrt 2)
    (hcMax_lo : Nat.ceil (cMaxOf (alphaOf σ p.m_j) * (2 : ℝ) ^ 64) + 2 ≤ p.cMaxFp.toNat)
    (hcMax_hi : p.cMaxFp.toNat ≤ Nat.ceil (cMaxOf (alphaOf σ p.m_j) * (2 : ℝ) ^ 64) + 3)
    (z_base : ℤ) {f : ℤ → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1) (q : ℕ) :
    topLintegral (klein1DModel p c_fp z_base q) (fun r => match r.1 with | none => 0 | some z => f z) ≤
      ENNReal.ofReal ((∑' z : ℤ, actual1DAccWeight σ p.m_j p.cMaxFp.toNat c_fp
          ((pow2GeomIndex p.m_j).symm (z - z_base)) * f z) / actual1DPAcc p c_fp z_base) := by
  have hpOk : KleinParamDomOk p := ⟨σ, hσ, hinv, hα_lo, hα_hi, hcMax_lo, hcMax_hi⟩
  have hsum_1 : (∑' z : ℤ, actual1DAccWeight σ p.m_j p.cMaxFp.toNat c_fp ((pow2GeomIndex p.m_j).symm (z - z_base))) =
      actual1DPAcc p c_fp z_base := by
    have h := bv64_actual1D_sum_eq hσ hcfp hinv hcMax_lo z_base (fun _ => 1)
    simp only [mul_one] at h; rw [← h, actual1DPAcc]
  have hsum_f := bv64_actual1D_sum_eq hσ hcfp hinv hcMax_lo z_base f
  obtain ⟨hpAcc_lo, _⟩ := actual1DPAcc_ge_3929 hpOk hcfp z_base
  generalize hZa_def : actual1DPAcc p c_fp z_base = Za at hsum_1 hpAcc_lo ⊢
  have hpAcc_pos : 0 < Za := by linarith only [hpAcc_lo]
  set M : ℝ := (∑' z : ℤ, actual1DAccWeight σ p.m_j p.cMaxFp.toNat c_fp ((pow2GeomIndex p.m_j).symm (z - z_base)) * f z) / Za
  have hM0 : 0 ≤ M := div_nonneg (tsum_nonneg fun z => mul_nonneg (actual1DAccWeight_nonneg _ _ _ _ _) (hf0 z)) hpAcc_pos.le
  have hM1 : M ≤ 1 := by
    dsimp only [M]; rw [div_le_one hpAcc_pos, ← hsum_1]
    have hs : Summable (fun z : ℤ => actual1DAccWeight σ p.m_j p.cMaxFp.toNat c_fp ((pow2GeomIndex p.m_j).symm (z - z_base))) := by
      let S : Finset ℤ := (Finset.univ ×ˢ (Finset.range 24 ×ˢ Finset.univ)).image (fun x => z_base + pow2GeomIndex p.m_j x)
      refine summable_of_ne_finset_zero (s := S) fun z hz => ?_
      unfold actual1DAccWeight
      have hgt : ¬(((pow2GeomIndex p.m_j).symm (z - z_base)).2.1 ≤ 23) := fun hle => hz (Finset.mem_image.mpr
        ⟨(pow2GeomIndex p.m_j).symm (z - z_base), by simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and, and_true]; omega,
         by rw [Equiv.apply_symm_apply]; ring⟩)
      simp only [hgt, false_and, ↓reduceIte]
    exact (hs.of_nonneg_of_le (fun z => mul_nonneg (actual1DAccWeight_nonneg _ _ _ _ _) (hf0 z))
      (fun z => mul_le_of_le_one_right (actual1DAccWeight_nonneg _ _ _ _ _) (hf1 z))).tsum_le_tsum
      (fun z => mul_le_of_le_one_right (actual1DAccWeight_nonneg _ _ _ _ _) (hf1 z)) hs
  obtain ⟨_, _, hre0, _, hre37⟩ := rEProb_bounds
  have hre1 : rEProb ≤ 1 := hre37.trans (by norm_num)
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    unfold klein1DModel
    by_cases hq5 : q < 5
    · simp only [hq5, ↓reduceDIte, topLintegral_pure, ENNReal.ofReal_zero, zero_le]
    · simp only [hq5, ↓reduceDIte]
      let accW : BitVec 64 → BitVec 64 → ℝ := fun w0 w2 =>
        if w0.toNat % 2 ^ 24 ≠ 0 ∧ (kleinProposalEval p c_fp z_base w0 w2).eInt < 96 then
          rEProb ^ (kleinProposalEval p c_fp z_base w0 w2).eInt *
            vnAccProb (((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64)
        else 0
      let cell : BitVec 64 → BitVec 64 → ℝ := fun w0 w2 =>
        accW w0 w2 * f (kleinProposalEval p c_fp z_base w0 w2).zCand + (1 - accW w0 w2) * M
      have haccW_bd : ∀ w0 w2, 0 ≤ accW w0 w2 ∧ accW w0 w2 ≤ 1 := fun w0 w2 => by
        dsimp only [accW]; split_ifs
        · have hp64 : (kleinProposalEval p c_fp z_base w0 w2).pFrac < 2 ^ 64 := Nat.mod_lt _ (by decide)
          have hu1 : ((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64 ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast hp64.le
          obtain ⟨h3, _, h1, _⟩ := vnAccProb_bounds (by positivity) hu1
          exact ⟨mul_nonneg (pow_nonneg hre0 _) (by linarith only [h3]),
                 (mul_le_of_le_one_right (pow_nonneg hre0 _) h1).trans (pow_le_one₀ hre0 hre1)⟩
        · exact ⟨le_rfl, zero_le_one⟩
      have hcell_nn : ∀ w0 w2, 0 ≤ cell w0 w2 := fun w0 w2 =>
        add_nonneg (mul_nonneg (haccW_bd w0 w2).1 (hf0 _)) (mul_nonneg (by linarith only [(haccW_bd w0 w2).2]) hM0)
      refine (topLintegral_bind_le _ _ _ (fun w0 => (∑ w2 : BitVec 64, cell w0 w2) / (2 : ℝ) ^ 64) fun w0 _ => ?_).trans ?_
      · by_cases hw0 : w0.toNat % 2 ^ 24 = 0
        · simp only [hw0, ↓reduceIte]
          refine (ih (q - 5) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
          have hc : (∑ w2 : BitVec 64, cell w0 w2) = (2 : ℝ) ^ 64 * M := by
            have heq : ∀ w2, cell w0 w2 = M := fun w2 => by
              dsimp only [cell, accW]; simp only [hw0, ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_mul, sub_zero, zero_add, one_mul]
            simp_rw [heq, Finset.sum_const, card_bv64, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          rw [hc, mul_div_cancel_left₀ _ (by positivity)]
        · simp only [hw0, ↓reduceIte]
          refine (topLintegral_bind_le _ _ _ (fun w2 => cell w0 w2) fun w2 _ => ?_).trans
            (le_of_eq (topLintegral_bv64_ofReal _ fun w2 => hcell_nn w0 w2))
          set prop := kleinProposalEval p c_fp z_base w0 w2
          by_cases he96 : 96 ≤ prop.eInt
          · simp only [he96, ↓reduceIte]
            refine (ih (q - 5) (by omega)).trans (ENNReal.ofReal_le_ofReal ?_)
            have hnot : ¬((kleinProposalEval p c_fp z_base w0 w2).eInt < 96) := by dsimp only [prop] at he96; omega
            dsimp only [cell, accW]
            simp only [hnot, and_false, ↓reduceIte, zero_mul, sub_zero, zero_add, one_mul, le_refl]
          · simp only [he96, ↓reduceIte]
            have hp64 : prop.pFrac < 2 ^ 64 := Nat.mod_lt _ (by decide)
            set u : ℝ := (prop.pFrac : ℝ) / (2 : ℝ) ^ 64
            have hu1 : u ≤ 1 := by dsimp only [u]; rw [div_le_one (by positivity)]; exact_mod_cast hp64.le
            obtain ⟨hvn3, _, hvn1, _⟩ := vnAccProb_bounds (by dsimp only [u]; positivity) hu1
            have hvn0 : 0 ≤ vnAccProb u := by linarith only [hvn3]
            set vVN : ℝ := vnAccProb u * f prop.zCand + (1 - vnAccProb u) * M
            have hvVN0 : 0 ≤ vVN := add_nonneg (mul_nonneg hvn0 (hf0 _)) (mul_nonneg (by linarith only [hvn1]) hM0)
            have hvVN1 : vVN ≤ 1 := by
              have h1' : vnAccProb u * f prop.zCand ≤ vnAccProb u := mul_le_of_le_one_right hvn0 (hf1 _)
              have h2' : (1 - vnAccProb u) * M ≤ 1 - vnAccProb u := mul_le_of_le_one_right (by linarith only [hvn1]) hM1
              dsimp only [vVN]; linarith only [h1', h2']
            refine (topLintegral_bind_le _ _ _ (fun re => match re.1 with | none => 0 | some true => vVN | some false => M) fun re _ => ?_).trans
              ((klein1DBernE_expect_le prop.eInt (q - 5) hvVN0 hvVN1 hM0 hM1).trans (ENNReal.ofReal_le_ofReal ?_))
            · cases re.1 with
              | none => rw [topLintegral_pure]
              | some b =>
                cases b with
                | false => exact ih (min re.2 (q - 5)) (by omega)
                | true =>
                  refine (topLintegral_bind_le _ _ _ (fun rvn => match rvn.1 with | none => 0 | some true => f prop.zCand | some false => M) fun rvn _ => ?_).trans
                    (klein1DVN_expect_le hp64 (min re.2 (q - 5)) (hf0 _) (hf1 _) hM0 hM1)
                  cases rvn.1 with
                  | none => rw [topLintegral_pure]
                  | some bvn =>
                    cases bvn with
                    | false => exact ih (min rvn.2 (q - 5)) (by omega)
                    | true =>
                      split_ifs
                      · rw [topLintegral_pure]
                      · rw [topLintegral_pure]; exact ENNReal.ofReal_le_ofReal (hf0 _)
            · have hacc_eq : accW w0 w2 = rEProb ^ prop.eInt * vnAccProb u := by
                dsimp only [accW, u, prop]
                simp only [hw0, ne_eq, not_false_eq_true, show (kleinProposalEval p c_fp z_base w0 w2).eInt < 96 by dsimp only [prop] at he96; omega, and_self, ↓reduceIte]
              dsimp only [cell, vVN]; rw [hacc_eq]; exact le_of_eq (by ring)
      · rw [topLintegral_bv64_ofReal _ fun w0 => div_nonneg (Finset.sum_nonneg fun w2 _ => hcell_nn w0 w2) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [← Finset.sum_div, div_div]
        have hacc_tot : (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, accW w0 w2) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) = Za := by
          rw [← hZa_def, actual1DPAcc]
        have hsplit : (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, cell w0 w2) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) =
            (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, accW w0 w2 * f (kleinProposalEval p c_fp z_base w0 w2).zCand) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) +
            (1 - Za) * M := by
          simp_rw [show ∀ w0 : BitVec 64, (∑ w2 : BitVec 64, cell w0 w2) =
              (∑ w2 : BitVec 64, accW w0 w2 * f (kleinProposalEval p c_fp z_base w0 w2).zCand) +
              (∑ w2 : BitVec 64, (1 - accW w0 w2) * M) from fun _ => Finset.sum_add_distrib, Finset.sum_add_distrib, add_div]
          have h2 : (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, (1 - accW w0 w2) * M) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) = (1 - Za) * M := by
            have hs1 : (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, (1 - accW w0 w2)) =
                ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) - ∑ w0 : BitVec 64, ∑ w2 : BitVec 64, accW w0 w2 := by
              rw [Finset.sum_congr rfl fun _ _ => Finset.sum_sub_distrib _ _, Finset.sum_sub_distrib,
                  Finset.sum_const, Finset.sum_const, card_bv64, nsmul_eq_mul, nsmul_eq_mul, mul_one,
                  Nat.cast_pow, Nat.cast_ofNat]
            have hs : (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, (1 - accW w0 w2) * M) =
                (((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) - ∑ w0 : BitVec 64, ∑ w2 : BitVec 64, accW w0 w2) * M := by
              rw [show (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, (1 - accW w0 w2) * M) =
                  (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, (1 - accW w0 w2)) * M by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm, hs1]
            rw [hs, mul_div_right_comm, sub_div, div_self (by positivity), hacc_tot]
          rw [h2]
        rw [hsplit]
        have hfirst : (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, accW w0 w2 * f (kleinProposalEval p c_fp z_base w0 w2).zCand) /
            ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) = Za * M := by
          have hc : (∑ w0 : BitVec 64, ∑ w2 : BitVec 64, accW w0 w2 * f (kleinProposalEval p c_fp z_base w0 w2).zCand) =
              ∑ w0 : BitVec 64, ∑ w2 : BitVec 64,
                if w0.toNat % 2 ^ 24 ≠ 0 ∧ (kleinProposalEval p c_fp z_base w0 w2).eInt < 96 then
                  rEProb ^ (kleinProposalEval p c_fp z_base w0 w2).eInt *
                    vnAccProb (((kleinProposalEval p c_fp z_base w0 w2).pFrac : ℝ) / (2 : ℝ) ^ 64) *
                    f (kleinProposalEval p c_fp z_base w0 w2).zCand
                else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by dsimp only [accW]; split_ifs <;> simp only [zero_mul]
          rw [hc, hsum_f]; dsimp only [M]; rw [mul_div_cancel₀ _ hpAcc_pos.ne']
        rw [hfirst]; linarith only []

-- =====================================================================
-- Section 2: Untruncated 1D Weight `klein1DFullWeight` & `klein1DFullPMF`
-- =====================================================================

/-- Untruncated 1D weight: agrees with `actual1DAccWeight` on the accepted window `G ≤ 23 ∧ quantExp < 96`
and uses exact `gaussianRho1D σ_exact (z - c_exact) / D_eff` outside (giving global two-sided density ratio!). -/
noncomputable def klein1DFullWeight (σ_eff σ_exact : ℝ) (m_j cMax_fp c_fp : ℕ)
    (z_base : ℤ) (c_exact : ℝ) (z : ℤ) : ℝ :=
  if ((pow2GeomIndex m_j).symm (z - z_base)).2.1 ≤ 23 ∧
      quantExp σ_eff m_j cMax_fp c_fp ((pow2GeomIndex m_j).symm (z - z_base)).1
        ((pow2GeomIndex m_j).symm (z - z_base)).2.1 ((pow2GeomIndex m_j).symm (z - z_base)).2.2 < 96 then
    actual1DAccWeight σ_eff m_j cMax_fp c_fp ((pow2GeomIndex m_j).symm (z - z_base))
  else
    gaussianRho1D σ_exact ((z : ℝ) - c_exact) /
      (4 * (2 : ℝ) ^ m_j * Real.exp (cMaxOf (alphaOf σ_eff m_j)))

/-- Exact global two-sided bounds & `TV ≤ 2^{-135}` for `klein1DFullWeight` (handles `σ_eff ≈ σ_exact`!). -/
theorem klein1DFullWeight_bounds {σ_eff σ_exact : ℝ}
    (hσe : (23 / 10 : ℝ) ≤ σ_eff) (hσx : (23 / 10 : ℝ) ≤ σ_exact)
    (hσrel : |σ_eff ^ (-2 : ℤ) - σ_exact ^ (-2 : ℤ)| ≤ (2 : ℝ) ^ (-60 : ℤ) * σ_eff ^ (-2 : ℤ))
    {m_j cMax_fp c_fp : ℕ} (hm : m_j ≤ 13) (hcfp : c_fp < 2 ^ 46)
    (hα_lo : 1 / Real.sqrt 2 ≤ alphaOf σ_eff m_j) (hα_hi : alphaOf σ_eff m_j ≤ Real.sqrt 2)
    (hcMax_lo : Nat.ceil (cMaxOf (alphaOf σ_eff m_j) * (2 : ℝ) ^ 64) ≤ cMax_fp)
    (hcMax_hi : cMax_fp ≤ Nat.ceil (cMaxOf (alphaOf σ_eff m_j) * (2 : ℝ) ^ 64) + 3)
    (z_base : ℤ) (c_exact : ℝ)
    (hcenter : |((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - c_exact| ≤
      65 * (2 : ℝ) ^ (-65 : ℤ) + (2 : ℝ) ^ (-46 : ℤ)) :
    let D := 4 * (2 : ℝ) ^ m_j * Real.exp (cMaxOf (alphaOf σ_eff m_j))
    let w := fun z : ℤ => klein1DFullWeight σ_eff σ_exact m_j cMax_fp c_fp z_base c_exact z
    let wa := fun z : ℤ => actual1DAccWeight σ_eff m_j cMax_fp c_fp ((pow2GeomIndex m_j).symm (z - z_base))
    (∀ z : ℤ, wa z ≤ w z) ∧
    (∀ z : ℤ, Real.exp (-(59 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) * gaussianRho1D σ_exact ((z : ℝ) - c_exact) ≤ D * w z ∧
          D * w z ≤ Real.exp ((59 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) * gaussianRho1D σ_exact ((z : ℝ) - c_exact)) ∧
    Summable w ∧
    (∑' z : ℤ, (w z - wa z)) ≤ (2 : ℝ) ^ (-135 : ℤ) := by
  intro D w wa
  have hσe_pos : 0 < σ_eff := by linarith only [hσe]
  have hσx_pos : 0 < σ_exact := by linarith only [hσx]
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hwa_le : ∀ z : ℤ, wa z ≤ w z := fun z => by
    dsimp only [wa, w, klein1DFullWeight]; split_ifs with h
    · exact le_rfl
    · unfold actual1DAccWeight; simp only [h, ↓reduceIte]; exact div_nonneg (Real.exp_pos _).le hD_pos.le
  have hpt : ∀ z : ℤ, Real.exp (-(59 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) * gaussianRho1D σ_exact ((z : ℝ) - c_exact) ≤ D * w z ∧
      D * w z ≤ Real.exp ((59 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) * gaussianRho1D σ_exact ((z : ℝ) - c_exact) := fun z => by
    set x := (pow2GeomIndex m_j).symm (z - z_base)
    have hx_eq : (pow2GeomIndex m_j).symm (z - z_base) = x := rfl
    dsimp only [w, klein1DFullWeight]
    rw [hx_eq]
    by_cases hgood : x.2.1 ≤ 23 ∧ quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2 < 96
    · simp only [hgood.1, hgood.2, and_self, ↓reduceIte]
      have hkx : z_base + pow2GeomIndex m_j (x.1, x.2.1, x.2.2) = z := by
        dsimp only [x]; rw [Equiv.apply_symm_apply]; ring
      have herr := (klein1D_quant_error_lt_two_neg40 hσe hm hgood.1 hcfp hα_hi hcMax_lo hcMax_hi z_base c_exact hcenter x.1 x.2.2).1
      rw [hkx] at herr
      have h2pow : (1 / 2 : ℝ) ^ x.2.1 = Real.exp (-(x.2.1 : ℝ) * Real.log 2) := by
        rw [one_div, inv_pow]; conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
      have hDprop : D * proposalProb m_j x.2.1 = Real.exp (cMaxOf (alphaOf σ_eff m_j) - (x.2.1 : ℝ) * Real.log 2) := by
        dsimp only [D]; unfold proposalProb; rw [h2pow]
        have h42 : (4 * (2 : ℝ) ^ m_j) ≠ 0 := by positivity
        calc 4 * (2 : ℝ) ^ m_j * Real.exp (cMaxOf (alphaOf σ_eff m_j)) * (1 / (4 * (2 : ℝ) ^ m_j) * Real.exp (-(x.2.1 : ℝ) * Real.log 2))
            = (4 * (2 : ℝ) ^ m_j * (1 / (4 * (2 : ℝ) ^ m_j))) * (Real.exp (cMaxOf (alphaOf σ_eff m_j)) * Real.exp (-(x.2.1 : ℝ) * Real.log 2)) := by ring
          _ = 1 * Real.exp (cMaxOf (alphaOf σ_eff m_j) + -(x.2.1 : ℝ) * Real.log 2) := by rw [mul_one_div_cancel h42, ← Real.exp_add]
          _ = Real.exp (cMaxOf (alphaOf σ_eff m_j) - (x.2.1 : ℝ) * Real.log 2) := by rw [one_mul]; congr 1; ring
      have hDw : D * actual1DAccWeight σ_eff m_j cMax_fp c_fp x =
          Real.exp (cMaxOf (alphaOf σ_eff m_j) - (x.2.1 : ℝ) * Real.log 2) *
            actualExpAcc (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2) := by
        unfold actual1DAccWeight; simp only [hgood.1, hgood.2, and_self, ↓reduceIte]; rw [← mul_assoc, hDprop]
      have hπd_le : Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_eff ^ 2 ≤ 120 := by
        have h1 := (abs_le.mp herr).1
        have hG : (x.2.1 : ℝ) ≤ 23 := by exact_mod_cast hgood.1
        have hln2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
        have hcMax_nn : 0 ≤ cMaxOf (alphaOf σ_eff m_j) := by unfold cMaxOf; positivity
        have h58 : (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) ≤ 1 := by norm_num
        have hGln : (x.2.1 : ℝ) * Real.log 2 ≤ 23 := by nlinarith only [hG, hln2, show (0 : ℝ) ≤ (x.2.1 : ℝ) by positivity, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
        linarith only [h1, hgood.2, hGln, hcMax_nn, h58]
      have hσ_shift : |Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_eff ^ 2 -
          Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2| ≤ 120 * (2 : ℝ) ^ (-60 : ℤ) := by
        have hrew : Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_eff ^ 2 - Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2 =
            (Real.pi * ((z : ℝ) - c_exact) ^ 2) * (σ_eff ^ (-2 : ℤ) - σ_exact ^ (-2 : ℤ)) := by
          rw [zpow_neg, zpow_neg]; norm_cast; ring
        rw [hrew, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi * ((z : ℝ) - c_exact) ^ 2)]
        calc (Real.pi * ((z : ℝ) - c_exact) ^ 2) * |σ_eff ^ (-2 : ℤ) - σ_exact ^ (-2 : ℤ)|
            ≤ (Real.pi * ((z : ℝ) - c_exact) ^ 2) * ((2 : ℝ) ^ (-60 : ℤ) * σ_eff ^ (-2 : ℤ)) :=
              mul_le_mul_of_nonneg_left hσrel (by positivity)
          _ = (Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_eff ^ 2) * (2 : ℝ) ^ (-60 : ℤ) := by
              rw [show σ_eff ^ (-2 : ℤ) = (σ_eff ^ 2)⁻¹ from by rw [zpow_neg, zpow_two, ← sq]]; ring
          _ ≤ 120 * (2 : ℝ) ^ (-60 : ℤ) := mul_le_mul_of_nonneg_right hπd_le (by positivity)
      have htot_err : |quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2 -
          (Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2 - (x.2.1 : ℝ) * Real.log 2 + cMaxOf (alphaOf σ_eff m_j))| ≤
          (585 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by
        have htri := abs_add_le
          (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2 - (Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_eff ^ 2 - (x.2.1 : ℝ) * Real.log 2 + cMaxOf (alphaOf σ_eff m_j)))
          (Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_eff ^ 2 - Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2)
        have hsum : (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2 - (Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_eff ^ 2 - (x.2.1 : ℝ) * Real.log 2 + cMaxOf (alphaOf σ_eff m_j))) +
            (Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_eff ^ 2 - Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2) =
            quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2 - (Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2 - (x.2.1 : ℝ) * Real.log 2 + cMaxOf (alphaOf σ_eff m_j)) := by ring
        rw [hsum] at htri
        have h120 : 120 * (2 : ℝ) ^ (-60 : ℤ) ≤ (5 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by norm_num
        linarith only [htri, herr, hσ_shift, h120]
      have hact_bd : (1 - (2 : ℝ) ^ (-118 : ℤ)) * Real.exp (-max 0 (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2)) ≤
          actualExpAcc (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2) ∧
          actualExpAcc (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2) ≤
          (1 + (2 : ℝ) ^ (-288 : ℤ)) * Real.exp (-max 0 (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2)) := by
        have h := actualExpAcc_mul_bounds (le_max_left 0 (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2))
          (max_lt (by norm_num) hgood.2)
        have hmax : actualExpAcc (max 0 (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2)) =
            actualExpAcc (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2) := by
          unfold actualExpAcc; rw [max_eq_right (le_max_left 0 _)]
        rwa [hmax] at h
      have hmax_err : |max 0 (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2) -
          (Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2 - (x.2.1 : ℝ) * Real.log 2 + cMaxOf (alphaOf σ_eff m_j))| ≤
          (586 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by
        by_cases hq0 : 0 ≤ quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2
        · rw [max_eq_right hq0]; exact htot_err.trans (by norm_num)
        · rw [max_eq_left (le_of_not_ge hq0)]
          have hqneg : quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2 < 0 := lt_of_not_ge hq0
          have hc0 : 0 ≤ (c_fp : ℝ) / (2 : ℝ) ^ 46 := by positivity
          have hc1 : (c_fp : ℝ) / (2 : ℝ) ^ 46 ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hcfp.le
          have hid0 := pow2Geom_E_nonneg hσe_pos m_j hc0 hc1 x.1 x.2.1 x.2.2
          have har := klein1D_arith_error_lt_two_neg56 hσe hm hgood.1 hcfp hcMax_lo hcMax_hi x.1 x.2.2
          have hqlo : -(2 : ℝ) ^ (-56 : ℤ) ≤ quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2 := by
            have h1 := (abs_lt.mp har).1
            have h2 := add_lt_add_left h1 (idealExp σ_eff m_j ((c_fp : ℝ) / (2 : ℝ) ^ 46) x.1 x.2.1 x.2.2)
            rw [sub_add_cancel] at h2
            exact (le_add_of_nonneg_right hid0).trans h2.le
          have htri := abs_add_le (0 - quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2)
            (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2 - (Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2 - (x.2.1 : ℝ) * Real.log 2 + cMaxOf (alphaOf σ_eff m_j)))
          have h0q : |0 - quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2| = -quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2 := by
            rw [zero_sub, abs_neg, abs_of_neg hqneg]
          rw [sub_add_sub_cancel, h0q] at htri
          have h56 : (2 : ℝ) ^ (-56 : ℤ) ≤ (1 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by norm_num
          have hnq : -quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2 ≤ (2 : ℝ) ^ (-56 : ℤ) := neg_le.mp hqlo
          exact htri.trans ((add_le_add (hnq.trans h56) htot_err).trans (le_of_eq (by ring)))
      rw [hDw]; unfold gaussianRho1D
      have hmerge : Real.exp (cMaxOf (alphaOf σ_eff m_j) - (x.2.1 : ℝ) * Real.log 2) *
          Real.exp (-max 0 (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2)) =
          Real.exp ((Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2 - (x.2.1 : ℝ) * Real.log 2 + cMaxOf (alphaOf σ_eff m_j)) -
            max 0 (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2)) *
            Real.exp (-Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hlo_e : Real.exp (-(4 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) ≤ 1 - (2 : ℝ) ^ (-118 : ℤ) := by
        have h1 : 1 - (4 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) + ((4 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) ^ 2 ≤ 1 - (2 : ℝ) ^ (-118 : ℤ) := by norm_num
        have h2 := Real.exp_bound (x := -(4 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) (by norm_num) (n := 2) (by decide)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, Nat.factorial] at h2
        have h3 := (abs_le.mp h2).2
        have h4 : |-(4 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)| = (4 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) := by rw [abs_of_neg (by norm_num)]; ring
        rw [h4] at h3; norm_num at h3; linarith only [h1, h3]
      have hhi_e : 1 + (2 : ℝ) ^ (-288 : ℤ) ≤ Real.exp ((4 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) := by
        have h1 := Real.add_one_le_exp ((4 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ))
        have h2 : (2 : ℝ) ^ (-288 : ℤ) ≤ (4 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) :=
          (zpow_le_zpow_right₀ (by norm_num) (by decide : (-288 : ℤ) ≤ -50)).trans (by norm_num)
        rw [add_comm (1 : ℝ)]
        exact (add_le_add_left h2 1).trans h1
      constructor
      · calc Real.exp (-(59 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) * Real.exp (-Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2)
            = Real.exp (-(4 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) *
              (Real.exp (-(586 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) * Real.exp (-Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2)) := by
              rw [← mul_assoc]; congr 1; rw [← Real.exp_add]; congr 1; ring
          _ ≤ (1 - (2 : ℝ) ^ (-118 : ℤ)) *
              (Real.exp ((Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2 - (x.2.1 : ℝ) * Real.log 2 + cMaxOf (alphaOf σ_eff m_j)) -
                max 0 (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2)) *
                Real.exp (-Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2)) :=
              mul_le_mul hlo_e (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by have := (abs_le.mp hmax_err).2; linarith only [this])) (Real.exp_pos _).le)
                (by positivity) (by norm_num)
          _ = Real.exp (cMaxOf (alphaOf σ_eff m_j) - (x.2.1 : ℝ) * Real.log 2) *
              ((1 - (2 : ℝ) ^ (-118 : ℤ)) * Real.exp (-max 0 (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2))) := by
              rw [← hmerge]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hact_bd.1 (Real.exp_pos _).le
      · calc _ ≤ Real.exp (cMaxOf (alphaOf σ_eff m_j) - (x.2.1 : ℝ) * Real.log 2) *
              ((1 + (2 : ℝ) ^ (-288 : ℤ)) * Real.exp (-max 0 (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2))) :=
              mul_le_mul_of_nonneg_left hact_bd.2 (Real.exp_pos _).le
          _ = (1 + (2 : ℝ) ^ (-288 : ℤ)) *
              (Real.exp ((Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2 - (x.2.1 : ℝ) * Real.log 2 + cMaxOf (alphaOf σ_eff m_j)) -
                max 0 (quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2)) *
                Real.exp (-Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2)) := by
              rw [← hmerge]; ring
          _ ≤ Real.exp ((4 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) *
              (Real.exp ((586 / 1000 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) * Real.exp (-Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2)) :=
              mul_le_mul hhi_e (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by have := (abs_le.mp hmax_err).1; linarith only [this])) (Real.exp_pos _).le)
                (by positivity) (Real.exp_pos _).le
          _ = Real.exp ((59 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) * Real.exp (-Real.pi * ((z : ℝ) - c_exact) ^ 2 / σ_exact ^ 2) := by
              rw [← mul_assoc]; congr 1; rw [← Real.exp_add]; congr 1; ring
    · simp only [hgood, ↓reduceIte]
      have hD_cancel : D * (gaussianRho1D σ_exact ((z : ℝ) - c_exact) / (4 * (2 : ℝ) ^ m_j * Real.exp (cMaxOf (alphaOf σ_eff m_j)))) =
          gaussianRho1D σ_exact ((z : ℝ) - c_exact) := by
        dsimp only [D]; exact mul_div_cancel₀ _ (by positivity)
      rw [hD_cancel]
      exact ⟨mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by norm_num)),
             le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (by norm_num))⟩
  have hsum_rho : Summable (fun z : ℤ => gaussianRho1D σ_exact ((z : ℝ) - c_exact)) :=
    (summable_gaussianRho1D hσx_pos (-c_exact)).congr fun z => by dsimp only [gaussianRho1D]; rw [sub_eq_add_neg]
  have hsum_w : Summable w := by
    refine Summable.of_nonneg_of_le (fun z => le_trans (actual1DAccWeight_nonneg _ _ _ _ _) (hwa_le z))
      (fun z => (le_div_iff₀ hD_pos).mpr (by rw [mul_comm]; exact (hpt z).2))
      ((hsum_rho.mul_left _).div_const D)
  have hsum_wa : Summable wa :=
    Summable.of_nonneg_of_le (fun z => actual1DAccWeight_nonneg _ _ _ _ _) hwa_le hsum_w
  have htail : (∑' z : ℤ, (w z - wa z)) ≤ (2 : ℝ) ^ (-135 : ℤ) := by
    obtain ⟨hs_prop, hsum_prop⟩ := summable_proposalProb m_j
    set e : (Bool × ℕ × Fin (2 ^ m_j)) ≃ ℤ := (pow2GeomIndex m_j).trans (Equiv.addLeft z_base)
    have hreind : (∑' z : ℤ, (w z - wa z)) = ∑' x : Bool × ℕ × Fin (2 ^ m_j), (w (e x) - wa (e x)) :=
      (Equiv.tsum_eq e _).symm
    rw [hreind]
    have hpt_tail : ∀ x : Bool × ℕ × Fin (2 ^ m_j), w (e x) - wa (e x) ≤ proposalProb m_j x.2.1 * (2 : ℝ) ^ (-135 : ℤ) := fun x => by
      have hsym : (pow2GeomIndex m_j).symm (e x - z_base) = x := by
        have hsub : e x - z_base = pow2GeomIndex m_j x := by change z_base + pow2GeomIndex m_j x - z_base = _; ring
        rw [hsub, Equiv.symm_apply_apply]
      dsimp only [w, wa, klein1DFullWeight]; rw [hsym]
      by_cases hgood : x.2.1 ≤ 23 ∧ quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2 < 96
      · simp only [hgood.1, hgood.2, and_self, ↓reduceIte, sub_self]; unfold proposalProb; positivity
      · simp only [hgood, ↓reduceIte]
        have hwa0 : actual1DAccWeight σ_eff m_j cMax_fp c_fp x = 0 := by unfold actual1DAccWeight; simp only [hgood, ↓reduceIte]
        rw [hwa0, sub_zero]
        have h2pow : (1 / 2 : ℝ) ^ x.2.1 = Real.exp (-(x.2.1 : ℝ) * Real.log 2) := by
          rw [one_div, inv_pow]; conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
        have hrew : gaussianRho1D σ_exact ((e x : ℝ) - c_exact) / D =
            proposalProb m_j x.2.1 * Real.exp (-(Real.pi * ((e x : ℝ) - c_exact) ^ 2 / σ_exact ^ 2 -
              (x.2.1 : ℝ) * Real.log 2 + cMaxOf (alphaOf σ_eff m_j))) := by
          dsimp only [D]; unfold gaussianRho1D proposalProb; rw [h2pow]
          have h2m : (2 : ℝ) ^ m_j ≠ 0 := by positivity
          have hex : Real.exp (-Real.pi * ((e x : ℝ) - c_exact) ^ 2 / σ_exact ^ 2) / Real.exp (cMaxOf (alphaOf σ_eff m_j)) =
              Real.exp (-(x.2.1 : ℝ) * Real.log 2) * Real.exp (-(Real.pi * ((e x : ℝ) - c_exact) ^ 2 / σ_exact ^ 2 -
                (x.2.1 : ℝ) * Real.log 2 + cMaxOf (alphaOf σ_eff m_j))) := by
            rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring
          calc Real.exp (-Real.pi * ((e x : ℝ) - c_exact) ^ 2 / σ_exact ^ 2) / (4 * (2 : ℝ) ^ m_j * Real.exp (cMaxOf (alphaOf σ_eff m_j)))
              = (1 / (4 * (2 : ℝ) ^ m_j)) * (Real.exp (-Real.pi * ((e x : ℝ) - c_exact) ^ 2 / σ_exact ^ 2) / Real.exp (cMaxOf (alphaOf σ_eff m_j))) := by
                field_simp [h2m, (Real.exp_pos _).ne']
            _ = _ := by rw [hex]; ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (by unfold proposalProb; positivity)
        have h1m_le : (1 - (2 : ℝ) ^ (-60 : ℤ)) * σ_eff ^ (-2 : ℤ) ≤ σ_exact ^ (-2 : ℤ) := by
          have h := (abs_le.mp hσrel).2; linarith only [h]
        have hratio_ge : (1 - (2 : ℝ) ^ (-60 : ℤ)) * (Real.pi * ((e x : ℝ) - c_exact) ^ 2 / σ_eff ^ 2) ≤
            Real.pi * ((e x : ℝ) - c_exact) ^ 2 / σ_exact ^ 2 := by
          have hrew1 : (1 - (2 : ℝ) ^ (-60 : ℤ)) * (Real.pi * ((e x : ℝ) - c_exact) ^ 2 / σ_eff ^ 2) =
              (Real.pi * ((e x : ℝ) - c_exact) ^ 2) * ((1 - (2 : ℝ) ^ (-60 : ℤ)) * σ_eff ^ (-2 : ℤ)) := by
            rw [show σ_eff ^ (-2 : ℤ) = (σ_eff ^ 2)⁻¹ from by rw [zpow_neg, zpow_two, ← sq]]; ring
          have hrew2 : Real.pi * ((e x : ℝ) - c_exact) ^ 2 / σ_exact ^ 2 =
              (Real.pi * ((e x : ℝ) - c_exact) ^ 2) * σ_exact ^ (-2 : ℤ) := by
            rw [show σ_exact ^ (-2 : ℤ) = (σ_exact ^ 2)⁻¹ from by rw [zpow_neg, zpow_two, ← sq]]; ring
          rw [hrew1, hrew2]; exact mul_le_mul_of_nonneg_left h1m_le (by positivity)
        have hexp_ge94 : (94 : ℝ) ≤ Real.pi * ((e x : ℝ) - c_exact) ^ 2 / σ_exact ^ 2 -
            (x.2.1 : ℝ) * Real.log 2 + cMaxOf (alphaOf σ_eff m_j) := by
          have hcMax_nn : 0 ≤ cMaxOf (alphaOf σ_eff m_j) := by unfold cMaxOf; positivity
          have hln2_le1 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
          by_cases hG23 : x.2.1 ≤ 23
          · have hge96 : 96 ≤ quantExp σ_eff m_j cMax_fp c_fp x.1 x.2.1 x.2.2 := le_of_not_gt fun hlt => hgood ⟨hG23, hlt⟩
            have herr := (klein1D_quant_error_lt_two_neg40 hσe hm hG23 hcfp hα_hi hcMax_lo hcMax_hi z_base c_exact hcenter x.1 x.2.2).1
            have hex_eq : ((z_base + pow2GeomIndex m_j (x.1, x.2.1, x.2.2) : ℤ) : ℝ) = (e x : ℝ) := by dsimp only [e]; rfl
            rw [hex_eq] at herr
            have hE_eff : (95 : ℝ) ≤ Real.pi * ((e x : ℝ) - c_exact) ^ 2 / σ_eff ^ 2 - (x.2.1 : ℝ) * Real.log 2 + cMaxOf (alphaOf σ_eff m_j) := by
              have h1 := (abs_le.mp herr).2; have h58 : (58 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) ≤ 1 := by norm_num
              linarith only [hge96, h1, h58]
            have hG : (x.2.1 : ℝ) ≤ 23 := by exact_mod_cast hG23
            have h1 : (2 : ℝ) ^ (-60 : ℤ) * ((x.2.1 : ℝ) * Real.log 2 + 95) ≤ 1 := by
              have h2 : (x.2.1 : ℝ) * Real.log 2 ≤ 23 := by nlinarith only [hG, hln2_le1, show (0 : ℝ) ≤ (x.2.1 : ℝ) by positivity, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
              exact (mul_le_mul_of_nonneg_left (show (x.2.1 : ℝ) * Real.log 2 + 95 ≤ 118 by linarith only [h2]) (by positivity)).trans (by norm_num)
            have hpi_ge : (95 : ℝ) + (x.2.1 : ℝ) * Real.log 2 - cMaxOf (alphaOf σ_eff m_j) ≤ Real.pi * ((e x : ℝ) - c_exact) ^ 2 / σ_eff ^ 2 := by
              linarith only [hE_eff]
            have hpi_ex : (1 - (2 : ℝ) ^ (-60 : ℤ)) * (95 + (x.2.1 : ℝ) * Real.log 2 - cMaxOf (alphaOf σ_eff m_j)) ≤
                Real.pi * ((e x : ℝ) - c_exact) ^ 2 / σ_exact ^ 2 :=
              (mul_le_mul_of_nonneg_left hpi_ge (by norm_num)).trans hratio_ge
            have hc60 : 0 ≤ (2 : ℝ) ^ (-60 : ℤ) * cMaxOf (alphaOf σ_eff m_j) := mul_nonneg (by positivity) hcMax_nn
            have hexp_id : (1 - (2 : ℝ) ^ (-60 : ℤ)) * (95 + (x.2.1 : ℝ) * Real.log 2 - cMaxOf (alphaOf σ_eff m_j)) =
                95 + (x.2.1 : ℝ) * Real.log 2 - cMaxOf (alphaOf σ_eff m_j) -
                (2 : ℝ) ^ (-60 : ℤ) * ((x.2.1 : ℝ) * Real.log 2 + 95) + (2 : ℝ) ^ (-60 : ℤ) * cMaxOf (alphaOf σ_eff m_j) := by ring
            rw [hexp_id] at hpi_ex
            set t1 : ℝ := (2 : ℝ) ^ (-60 : ℤ) * ((x.2.1 : ℝ) * Real.log 2 + 95)
            set t2 : ℝ := (2 : ℝ) ^ (-60 : ℤ) * cMaxOf (alphaOf σ_eff m_j)
            have ht1 : t1 ≤ 1 := h1
            have ht2 : 0 ≤ t2 := hc60
            change 95 + (x.2.1 : ℝ) * Real.log 2 - cMaxOf (alphaOf σ_eff m_j) - t1 + t2 ≤ Real.pi * ((e x : ℝ) - c_exact) ^ 2 / σ_exact ^ 2 at hpi_ex
            linarith only [hpi_ex, ht1, ht2]
          · have hG24 : (24 : ℝ) ≤ (x.2.1 : ℝ) := by exact_mod_cast (show 24 ≤ x.2.1 by omega)
            have hc0 : 0 ≤ (c_fp : ℝ) / (2 : ℝ) ^ 46 := by positivity
            have hc1 : (c_fp : ℝ) / (2 : ℝ) ^ 46 ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast hcfp.le
            have hdist := kleinDist_ge_G_mul_pow m_j hc0 hc1 x.1 x.2.1 x.2.2
            have habs_q := kleinDist_eq_abs m_j hc0 hc1 x.1 x.2.1 x.2.2
            have hdiff_ex : |((e x : ℝ) - c_exact)| ≥ (x.2.1 : ℝ) * (2 : ℝ) ^ m_j - 2 := by
              have h1 : ((e x : ℝ) - c_exact) = (((pow2GeomIndex m_j x : ℤ) : ℝ) - (c_fp : ℝ) / (2 : ℝ) ^ 46) +
                  (((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - c_exact) := by
                have hex_z : e x = z_base + pow2GeomIndex m_j x := rfl
                rw [hex_z]; push_cast; ring
              have htri := abs_sub_abs_le_abs_sub (((pow2GeomIndex m_j x : ℤ) : ℝ) - (c_fp : ℝ) / (2 : ℝ) ^ 46)
                (-(((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - c_exact))
              rw [sub_neg_eq_add, ← h1, abs_neg, habs_q] at htri
              have hc2 : 65 * (2 : ℝ) ^ (-65 : ℤ) + (2 : ℝ) ^ (-46 : ℤ) ≤ 2 := by norm_num
              linarith only [htri, hdist, hcenter, hc2]
            have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m_j := one_le_pow₀ (by norm_num)
            have hdist_lo : ((x.2.1 : ℝ) - 2) * (2 : ℝ) ^ m_j ≤ |((e x : ℝ) - c_exact)| := by nlinarith only [hdiff_ex, hpow_ge1]
            have halpha_sq : (1 / (4 * Real.pi)) ≤ ((2 : ℝ) ^ m_j / σ_eff) ^ 2 := by
              have h1 := pow_le_pow_left₀ (by positivity) hα_lo 2
              unfold alphaOf tauOfSigma at h1
              rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), div_pow, div_pow, Real.sq_sqrt (by positivity)] at h1
              have hpi_pos := Real.pi_pos
              have heq : ((2 : ℝ) ^ m_j) ^ 2 / (σ_eff ^ 2 / (2 * Real.pi)) = ((2 : ℝ) ^ m_j / σ_eff) ^ 2 * (2 * Real.pi) := by
                rw [div_pow]; field_simp [hσe_pos.ne', hpi_pos.ne']
              rw [heq] at h1
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)]
              nlinarith only [h1, hpi_pos]
            have hpi_sq : ((x.2.1 : ℝ) - 2) ^ 2 / 4 ≤ Real.pi * ((e x : ℝ) - c_exact) ^ 2 / σ_eff ^ 2 := by
              have hsq : (((x.2.1 : ℝ) - 2) * (2 : ℝ) ^ m_j) ^ 2 ≤ ((e x : ℝ) - c_exact) ^ 2 := by
                rw [← sq_abs ((e x : ℝ) - c_exact)]
                exact pow_le_pow_left₀ (by nlinarith only [hG24, hpow_ge1]) hdist_lo 2
              calc ((x.2.1 : ℝ) - 2) ^ 2 / 4
                  = Real.pi * ((x.2.1 : ℝ) - 2) ^ 2 * (1 / (4 * Real.pi)) := by field_simp [Real.pi_pos.ne']
                _ ≤ Real.pi * ((x.2.1 : ℝ) - 2) ^ 2 * ((2 : ℝ) ^ m_j / σ_eff) ^ 2 :=
                    mul_le_mul_of_nonneg_left halpha_sq (by positivity)
                _ = Real.pi * (((x.2.1 : ℝ) - 2) * (2 : ℝ) ^ m_j) ^ 2 / σ_eff ^ 2 := by rw [mul_pow, div_pow]; ring
                _ ≤ Real.pi * ((e x : ℝ) - c_exact) ^ 2 / σ_eff ^ 2 :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le) (sq_nonneg _)
            have hquad : (94 : ℝ) + (x.2.1 : ℝ) ≤ (1 - (2 : ℝ) ^ (-60 : ℤ)) * (((x.2.1 : ℝ) - 2) ^ 2 / 4) := by
              have h60 : (2 : ℝ) ^ (-60 : ℤ) ≤ 1 / 100 := by norm_num
              have hsq_nn : 0 ≤ ((x.2.1 : ℝ) - 2) ^ 2 / 4 := by positivity
              have h1 := mul_le_mul_of_nonneg_right (show (99 / 100 : ℝ) ≤ 1 - (2 : ℝ) ^ (-60 : ℤ) by linarith only [h60]) hsq_nn
              nlinarith only [h1, hG24]
            have hGln : (x.2.1 : ℝ) * Real.log 2 ≤ (x.2.1 : ℝ) := mul_le_of_le_one_right (by linarith only [hG24]) hln2_le1
            have hpi_ex := (mul_le_mul_of_nonneg_left hpi_sq (by norm_num)).trans hratio_ge
            linarith only [hquad, hpi_ex, hGln, hcMax_nn]
        have hexp94 : Real.exp (-94) ≤ (2 : ℝ) ^ (-135 : ℤ) := by
          have h135 : (135 : ℝ) * Real.log 2 ≤ 94 := by linarith only [Real.log_two_lt_d9]
          have h2eq : (2 : ℝ) ^ (-135 : ℤ) = Real.exp (-(135 : ℝ) * Real.log 2) := by
            rw [zpow_neg, show (135 : ℤ) = (135 : ℕ) from rfl, zpow_natCast, neg_mul, Real.exp_neg]
            congr 1; conv_lhs => rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
            rw [← Real.exp_nat_mul]; simp only [Nat.cast_ofNat]
          rw [h2eq]; exact Real.exp_le_exp.mpr (by linarith only [h135])
        exact (Real.exp_le_exp.mpr (by linarith only [hexp_ge94])).trans hexp94
    have hsum_diff : Summable (fun x : Bool × ℕ × Fin (2 ^ m_j) => w (e x) - wa (e x)) :=
      (hsum_w.sub hsum_wa).comp_injective e.injective
    exact (hsum_diff.tsum_le_tsum hpt_tail (hs_prop.mul_right _)).trans
      (by rw [tsum_mul_right, hsum_prop, one_mul])
  exact ⟨hwa_le, hpt, hsum_w, htail⟩

/-- Normalized untruncated 1D `PMF ℤ` extending `klein1DModel`. -/
noncomputable def klein1DFullPMF (σ_eff σ_exact : ℝ) (m_j cMax_fp c_fp : ℕ)
    (z_base : ℤ) (c_exact : ℝ)
    (hsum : Summable (klein1DFullWeight σ_eff σ_exact m_j cMax_fp c_fp z_base c_exact))
    (hZpos : 0 < ∑' z : ℤ, klein1DFullWeight σ_eff σ_exact m_j cMax_fp c_fp z_base c_exact z) : PMF ℤ :=
  ⟨fun z => ENNReal.ofReal (klein1DFullWeight σ_eff σ_exact m_j cMax_fp c_fp z_base c_exact z /
      ∑' u : ℤ, klein1DFullWeight σ_eff σ_exact m_j cMax_fp c_fp z_base c_exact u), by
    have hnn : ∀ z, 0 ≤ klein1DFullWeight σ_eff σ_exact m_j cMax_fp c_fp z_base c_exact z /
        ∑' u : ℤ, klein1DFullWeight σ_eff σ_exact m_j cMax_fp c_fp z_base c_exact u := fun z =>
      div_nonneg (by unfold klein1DFullWeight; split_ifs
                     · exact actual1DAccWeight_nonneg _ _ _ _ _
                     · exact div_nonneg (Real.exp_pos _).le (by positivity)) hZpos.le
    have h1 : HasSum (fun z : ℤ => klein1DFullWeight σ_eff σ_exact m_j cMax_fp c_fp z_base c_exact z /
        ∑' u : ℤ, klein1DFullWeight σ_eff σ_exact m_j cMax_fp c_fp z_base c_exact u) 1 := by
      have h := (hsum.div_const (∑' u : ℤ, klein1DFullWeight σ_eff σ_exact m_j cMax_fp c_fp z_base c_exact u)).hasSum
      rwa [tsum_div_const, div_self hZpos.ne'] at h
    exact hasSum_ennreal_ofReal hnn h1⟩

/-- Exact ideal 1D discrete Gaussian `PMF ℤ` (used on the unreachable `∃ i > j, |z_i| ≥ 2^56` branch!). -/
noncomputable def ideal1DGaussPMF {σ : ℝ} (hσ : 0 < σ) (c : ℝ) : PMF ℤ :=
  ⟨fun z => ENNReal.ofReal (gaussianRho1D σ ((z : ℝ) - c) / ∑' u : ℤ, gaussianRho1D σ ((u : ℝ) - c)), by
    have hsum : Summable (fun z : ℤ => gaussianRho1D σ ((z : ℝ) - c)) :=
      (summable_gaussianRho1D hσ (-c)).congr fun z => by dsimp only [gaussianRho1D]; rw [sub_eq_add_neg]
    have hZpos : 0 < ∑' u : ℤ, gaussianRho1D σ ((u : ℝ) - c) :=
      lt_of_lt_of_le (Real.exp_pos _) (hsum.le_tsum 0 fun u _ => (Real.exp_pos _).le)
    have h1 : HasSum (fun z : ℤ => gaussianRho1D σ ((z : ℝ) - c) / ∑' u : ℤ, gaussianRho1D σ ((u : ℝ) - c)) 1 := by
      have h := (hsum.div_const (∑' u : ℤ, gaussianRho1D σ ((u : ℝ) - c))).hasSum
      rwa [tsum_div_const, div_self hZpos.ne'] at h
    exact hasSum_ennreal_ofReal (fun _ => div_nonneg (Real.exp_pos _).le hZpos.le) h1⟩

-- =====================================================================
-- Section 3: Full `d`-Dimensional `kleinNDFullPMF`, Density Ratio & Coupling
-- =====================================================================

/-- Exact per-coordinate validity bundle linking `M_klein, params` to GSO `(r, mu)` and `s_top`. -/
structure KleinNDParamValid (d : ℕ) (M_klein : ℕ → ℕ → ℤ) (params : ℕ → KleinCoordParam) where
  hd65    : d ≤ 65
  s_top   : ℝ
  hs_pos  : 0 < s_top
  r       : Fin d → ℝ
  hr_pos  : ∀ j : Fin d, 0 < r j
  mu      : Fin d → Fin d → ℝ
  hmu     : ∀ i j : Fin d, j < i → |mu i j| ≤ 501 / 1000
  hM      : ∀ i j : Fin d, j < i →
    |((M_klein i.val j.val : ℝ) / (2 : ℝ) ^ 126) - (-mu i j)| ≤ (2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (-187 : ℤ)
  σ_eff   : Fin d → ℝ
  hσx_ge  : ∀ j : Fin d, (23 / 10 : ℝ) ≤ s_top / r j
  hσe_ge  : ∀ j : Fin d, (23 / 10 : ℝ) ≤ σ_eff j
  hσrel   : ∀ j : Fin d, |(σ_eff j) ^ (-2 : ℤ) - (s_top / r j) ^ (-2 : ℤ)| ≤ (2 : ℝ) ^ (-60 : ℤ) * (σ_eff j) ^ (-2 : ℤ)
  hinv    : ∀ j : Fin d, (params j.val).invSig2 = Nat.floor ((Real.pi / (σ_eff j) ^ 2) * (2 : ℝ) ^ 104)
  hα_lo   : ∀ j : Fin d, 1 / Real.sqrt 2 ≤ alphaOf (σ_eff j) (params j.val).m_j
  hα_hi   : ∀ j : Fin d, alphaOf (σ_eff j) (params j.val).m_j ≤ Real.sqrt 2
  hcMax_lo : ∀ j : Fin d, Nat.ceil (cMaxOf (alphaOf (σ_eff j) (params j.val).m_j) * (2 : ℝ) ^ 64) + 2 ≤ (params j.val).cMaxFp.toNat
  hcMax_hi : ∀ j : Fin d, (params j.val).cMaxFp.toNat ≤ Nat.ceil (cMaxOf (alphaOf (σ_eff j) (params j.val).m_j) * (2 : ℝ) ^ 64) + 3

namespace KleinNDParamValid

/-- Exact center `c_exact` at coordinate `j` given suffix list `zSuff` (holding `[z_{j+1}, ..., z_{d-1}]`). -/
def cExactSuff {d : ℕ} {M : ℕ → ℕ → ℤ} {P : ℕ → KleinCoordParam}
    (hV : KleinNDParamValid d M P) (j : Fin d) (zSuff : List ℤ) : ℝ :=
  -(∑ t ∈ Finset.range (d - 1 - j.val),
    if ht : j.val + 1 + t < d then hV.mu ⟨j.val + 1 + t, ht⟩ j * (zSuff.getD t 0 : ℝ) else 0)

theorem cExactSuff_ofFn {d : ℕ} {M : ℕ → ℕ → ℤ} {P : ℕ → KleinCoordParam}
    (hV : KleinNDParamValid d M P) (z : Fin d → ℤ) (j : Fin d) :
    hV.cExactSuff j ((List.ofFn z).drop (j.val + 1)) = kleinCenter hV.mu z j := by
  unfold cExactSuff kleinCenter
  congr 1
  refine Finset.sum_bij (fun t ht => ⟨j.val + 1 + t, by have := Finset.mem_range.mp ht; omega⟩) ?_ ?_ ?_ ?_
  · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
  · intro t1 _ t2 _ h; simp only [Fin.mk.injEq] at h; omega
  · intro i hi
    have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
    exact ⟨i.val - (j.val + 1), Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
  · intro t ht
    have hlt : j.val + 1 + t < d := by have := Finset.mem_range.mp ht; omega
    simp only [hlt, ↓reduceDIte]
    have hget : ((List.ofFn z).drop (j.val + 1)).getD t 0 = z ⟨j.val + 1 + t, hlt⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_ofFn]
      simp only [hlt, ↓reduceDIte, Option.getD_some]
    rw [hget]

private theorem center_err_of_suff {d : ℕ} {M : ℕ → ℕ → ℤ} {P : ℕ → KleinCoordParam}
    (hV : KleinNDParamValid d M P) (j : Fin d) (zSuff : List ℤ)
    (hbd : ∀ t < d - 1 - j.val, |(zSuff.getD t 0 : ℝ)| < (2 : ℝ) ^ 56) :
    let acc : ℤ := ∑ t ∈ Finset.range (d - 1 - j.val), M (j.val + 1 + t) j.val * zSuff.getD t 0
    let z_base : ℤ := acc / (2 ^ 126 : ℤ)
    let c_fp : ℕ := (acc % (2 ^ 126 : ℤ)).toNat / 2 ^ 80
    |((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - hV.cExactSuff j zSuff| ≤
      65 * (2 : ℝ) ^ (-65 : ℤ) + (2 : ℝ) ^ (-46 : ℤ) := by
  intro acc z_base c_fp
  have hmod_nn : 0 ≤ acc % (2 ^ 126 : ℤ) := Int.emod_nonneg acc (by positivity)
  have hacc_eq : (acc : ℝ) / (2 : ℝ) ^ 126 = (z_base : ℝ) + ((acc % (2 ^ 126 : ℤ)).toNat : ℝ) / (2 : ℝ) ^ 126 := by
    have hdm := Int.mul_ediv_add_emod acc (2 ^ 126 : ℤ)
    have hcast : (acc : ℝ) = (2 : ℝ) ^ 126 * (z_base : ℝ) + ((acc % (2 ^ 126 : ℤ)).toNat : ℝ) := by
      have h1 : ((acc % (2 ^ 126 : ℤ)).toNat : ℤ) = acc % (2 ^ 126 : ℤ) := Int.toNat_of_nonneg hmod_nn
      dsimp only [z_base]; exact_mod_cast (by linarith only [hdm, h1] : acc = (2 ^ 126 : ℤ) * (acc / (2 ^ 126 : ℤ)) + ((acc % (2 ^ 126 : ℤ)).toNat : ℤ))
    rw [hcast, add_div, mul_div_cancel_left₀ _ (by positivity)]
  have htrunc : |((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - (acc : ℝ) / (2 : ℝ) ^ 126| ≤ (2 : ℝ) ^ (-46 : ℤ) := by
    rw [hacc_eq]
    have hrem : c_fp * 2 ^ 80 ≤ (acc % (2 ^ 126 : ℤ)).toNat ∧ (acc % (2 ^ 126 : ℤ)).toNat < (c_fp + 1) * 2 ^ 80 := by
      dsimp only [c_fp]
      have h1 := Nat.div_add_mod (acc % (2 ^ 126 : ℤ)).toNat (2 ^ 80)
      have h2 := Nat.mod_lt (acc % (2 ^ 126 : ℤ)).toNat (by positivity : 0 < 2 ^ 80)
      exact ⟨by omega, by omega⟩
    have hr1 : (c_fp : ℝ) / (2 : ℝ) ^ 46 ≤ ((acc % (2 ^ 126 : ℤ)).toNat : ℝ) / (2 : ℝ) ^ 126 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (c_fp : ℝ) * (2 : ℝ) ^ 80 ≤ ((acc % (2 ^ 126 : ℤ)).toNat : ℝ) := by exact_mod_cast hrem.1
      have h2 : (2 : ℝ) ^ 126 = (2 : ℝ) ^ 80 * (2 : ℝ) ^ 46 := by norm_num
      rw [h2]; nlinarith only [h1, (by positivity : (0 : ℝ) < (2 : ℝ) ^ 46)]
    have hr2 : ((acc % (2 ^ 126 : ℤ)).toNat : ℝ) / (2 : ℝ) ^ 126 ≤ (c_fp : ℝ) / (2 : ℝ) ^ 46 + (2 : ℝ) ^ (-46 : ℤ) := by
      have h1 : ((acc % (2 ^ 126 : ℤ)).toNat : ℝ) ≤ ((c_fp : ℝ) + 1) * (2 : ℝ) ^ 80 := by exact_mod_cast hrem.2.le
      have h2 : ((acc % (2 ^ 126 : ℤ)).toNat : ℝ) / (2 : ℝ) ^ 126 ≤ ((c_fp : ℝ) + 1) / (2 : ℝ) ^ 46 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : (2 : ℝ) ^ 126 = (2 : ℝ) ^ 80 * (2 : ℝ) ^ 46 := by norm_num
        rw [h3]; nlinarith only [h1, (by positivity : (0 : ℝ) < (2 : ℝ) ^ 46)]
      have h4 : ((c_fp : ℝ) + 1) / (2 : ℝ) ^ 46 = (c_fp : ℝ) / (2 : ℝ) ^ 46 + (2 : ℝ) ^ (-46 : ℤ) := by
        rw [add_div, zpow_neg, show (46 : ℤ) = (46 : ℕ) from rfl, zpow_natCast, one_div]
      linarith only [h2, h4]
    rw [abs_le]; constructor <;> linarith only [hr1, hr2]
  have hmat : |(acc : ℝ) / (2 : ℝ) ^ 126 - hV.cExactSuff j zSuff| ≤ 65 * (2 : ℝ) ^ (-65 : ℤ) := by
    have hdiff : (acc : ℝ) / (2 : ℝ) ^ 126 - hV.cExactSuff j zSuff =
        ∑ t ∈ Finset.range (d - 1 - j.val),
          (if ht : j.val + 1 + t < d then
            ((M (j.val + 1 + t) j.val : ℝ) / (2 : ℝ) ^ 126 - (-hV.mu ⟨j.val + 1 + t, ht⟩ j)) * (zSuff.getD t 0 : ℝ)
          else 0) := by
      unfold cExactSuff; dsimp only [acc]
      have hcast : ((∑ t ∈ Finset.range (d - 1 - j.val), M (j.val + 1 + t) j.val * zSuff.getD t 0 : ℤ) : ℝ) =
          ∑ t ∈ Finset.range (d - 1 - j.val), (M (j.val + 1 + t) j.val : ℝ) * (zSuff.getD t 0 : ℝ) := by push_cast; rfl
      rw [hcast, Finset.sum_div, sub_neg_eq_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hlt : j.val + 1 + t < d := by have := Finset.mem_range.mp ht; omega
      simp only [hlt, ↓reduceDIte]; ring
    rw [hdiff]
    have hterm : ∀ t ∈ Finset.range (d - 1 - j.val),
        |if ht : j.val + 1 + t < d then
            ((M (j.val + 1 + t) j.val : ℝ) / (2 : ℝ) ^ 126 - (-hV.mu ⟨j.val + 1 + t, ht⟩ j)) * (zSuff.getD t 0 : ℝ)
          else 0| ≤ (2 : ℝ) ^ (-65 : ℤ) := fun t ht => by
      have hlt : j.val + 1 + t < d := by have := Finset.mem_range.mp ht; omega
      simp only [hlt, ↓reduceDIte, abs_mul]
      have hM1 := hV.hM ⟨j.val + 1 + t, hlt⟩ j (by simp only [Fin.lt_def]; omega)
      have hz1 := (hbd t (Finset.mem_range.mp ht)).le
      have hprod := mul_le_mul hM1 hz1 (abs_nonneg _) (by positivity)
      have htol : ((2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (-187 : ℤ)) * (2 : ℝ) ^ 56 ≤ (2 : ℝ) ^ (-65 : ℤ) := by
        have h1 : (2 : ℝ) ^ (-187 : ℤ) ≤ (2 : ℝ) ^ (-127 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by decide)
        have h2 : ((2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (-127 : ℤ)) * (2 : ℝ) ^ 56 = (2 : ℝ) ^ (-70 : ℤ) := by
          rw [show (2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (-127 : ℤ) = (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-127 : ℤ) by norm_num,
              ← zpow_add₀ (by norm_num), show (2 : ℝ) ^ 56 = (2 : ℝ) ^ (56 : ℤ) by norm_cast, ← zpow_add₀ (by norm_num),
              show (1 : ℤ) + -127 + 56 = -70 by decide]
        have h3 : (2 : ℝ) ^ (-70 : ℤ) ≤ (2 : ℝ) ^ (-65 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by decide)
        have h4 : ((2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (-187 : ℤ)) * (2 : ℝ) ^ 56 ≤ ((2 : ℝ) ^ (-127 : ℤ) + (2 : ℝ) ^ (-127 : ℤ)) * (2 : ℝ) ^ 56 :=
          mul_le_mul_of_nonneg_right (by linarith only [h1]) (by positivity)
        linarith only [h4, h2, h3]
      exact hprod.trans htol
    calc _ ≤ ∑ t ∈ Finset.range (d - 1 - j.val), _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ Finset.range (d - 1 - j.val), (2 : ℝ) ^ (-65 : ℤ) := Finset.sum_le_sum hterm
      _ = ((d - 1 - j.val : ℕ) : ℝ) * (2 : ℝ) ^ (-65 : ℤ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ 65 * (2 : ℝ) ^ (-65 : ℤ) := mul_le_mul_of_nonneg_right (by exact_mod_cast (show d - 1 - j.val ≤ 65 by have := hV.hd65; omega)) (by positivity)
  have htri := abs_add_le (((z_base : ℝ) + (c_fp : ℝ) / (2 : ℝ) ^ 46) - (acc : ℝ) / (2 : ℝ) ^ 126)
    ((acc : ℝ) / (2 : ℝ) ^ 126 - hV.cExactSuff j zSuff)
  rw [sub_add_sub_cancel] at htri; linarith only [htri, htrunc, hmat]

/-- Single-coordinate untruncated `PMF ℤ` matching `klein1DModel` on `|z_i| < 2^56` and exact ideal Gaussian outside. -/
noncomputable def stepPMF {d : ℕ} {M : ℕ → ℕ → ℤ} {P : ℕ → KleinCoordParam}
    (hV : KleinNDParamValid d M P) (j : Fin d) (zSuff : List ℤ) : PMF ℤ :=
  open Classical in
  if hbd : ∀ t < d - 1 - j.val, |(zSuff.getD t 0 : ℝ)| < (2 : ℝ) ^ 56 then
    let acc : ℤ := ∑ t ∈ Finset.range (d - 1 - j.val), M (j.val + 1 + t) j.val * zSuff.getD t 0
    let z_base : ℤ := acc / (2 ^ 126 : ℤ)
    let c_fp : ℕ := (acc % (2 ^ 126 : ℤ)).toNat / 2 ^ 80
    have hcfp : c_fp < 2 ^ 46 := by
      have h1 : (acc % (2 ^ 126 : ℤ)).toNat < 2 ^ 126 := by
        have hlt := Int.emod_lt_of_pos acc (by positivity : (0 : ℤ) < 2 ^ 126)
        have hnn := Int.emod_nonneg acc (by positivity : (2 ^ 126 : ℤ) ≠ 0)
        exact_mod_cast (by rw [Int.toNat_of_nonneg hnn]; exact hlt : ((acc % (2 ^ 126 : ℤ)).toNat : ℤ) < 2 ^ 126)
      exact Nat.div_lt_of_lt_mul (by exact h1.trans_eq (by norm_num))
    have hfw := klein1DFullWeight_bounds (hV.hσe_ge j) (hV.hσx_ge j) (hV.hσrel j)
      (P j.val).hm_j hcfp (hV.hα_lo j) (hV.hα_hi j) (le_trans (Nat.le_add_right _ 2) (hV.hcMax_lo j))
      (hV.hcMax_hi j) z_base (hV.cExactSuff j zSuff) (hV.center_err_of_suff j zSuff hbd)
    have hZpos : 0 < ∑' z : ℤ, klein1DFullWeight (hV.σ_eff j) (hV.s_top / hV.r j) (P j.val).m_j
        (P j.val).cMaxFp.toNat c_fp z_base (hV.cExactSuff j zSuff) z := by
      have hDpos : (0 : ℝ) < 4 * (2 : ℝ) ^ (P j.val).m_j * Real.exp (cMaxOf (alphaOf (hV.σ_eff j) (P j.val).m_j)) := by positivity
      have hw0 : 0 < klein1DFullWeight (hV.σ_eff j) (hV.s_top / hV.r j) (P j.val).m_j
          (P j.val).cMaxFp.toNat c_fp z_base (hV.cExactSuff j zSuff) 0 := by
        have h0 := (hfw.2.1 0).1
        have hpos : 0 < Real.exp (-(59 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) * gaussianRho1D (hV.s_top / hV.r j) ((0 : ℝ) - hV.cExactSuff j zSuff) :=
          mul_pos (Real.exp_pos _) (Real.exp_pos _)
        exact pos_of_mul_pos_right (lt_of_lt_of_le hpos h0) hDpos.le
      exact lt_of_lt_of_le hw0 (hfw.2.2.1.le_tsum 0 fun u _ => le_trans (actual1DAccWeight_nonneg _ _ _ _ _) (hfw.1 u))
    klein1DFullPMF (hV.σ_eff j) (hV.s_top / hV.r j) (P j.val).m_j (P j.val).cMaxFp.toNat c_fp z_base (hV.cExactSuff j zSuff) hfw.2.2.1 hZpos
  else
    ideal1DGaussPMF (div_pos hV.hs_pos (hV.hr_pos j)) (hV.cExactSuff j zSuff)

theorem stepPMF_apply_of_bd {d : ℕ} {M : ℕ → ℕ → ℤ} {P : ℕ → KleinCoordParam}
    (hV : KleinNDParamValid d M P) (j : Fin d) (zSuff : List ℤ)
    (hbd : ∀ t < d - 1 - j.val, |(zSuff.getD t 0 : ℝ)| < (2 : ℝ) ^ 56) (z : ℤ) :
    let acc : ℤ := ∑ t ∈ Finset.range (d - 1 - j.val), M (j.val + 1 + t) j.val * zSuff.getD t 0
    let z_base : ℤ := acc / (2 ^ 126 : ℤ)
    let c_fp : ℕ := (acc % (2 ^ 126 : ℤ)).toNat / 2 ^ 80
    let w := klein1DFullWeight (hV.σ_eff j) (hV.s_top / hV.r j) (P j.val).m_j (P j.val).cMaxFp.toNat c_fp z_base (hV.cExactSuff j zSuff)
    hV.stepPMF j zSuff z = ENNReal.ofReal (w z / ∑' u : ℤ, w u) := by
  unfold stepPMF
  split_ifs with h
  · rfl
  · exact absurd hbd h

/-- Global two-sided 1D density ratio for `stepPMF` on EVERY `(j, zSuff, z)`. -/
theorem stepPMF_bounds {d : ℕ} {M : ℕ → ℕ → ℤ} {P : ℕ → KleinCoordParam}
    (hV : KleinNDParamValid d M P) (j : Fin d) (zSuff : List ℤ) (z : ℤ) :
    let σ := hV.s_top / hV.r j
    (1 - 21 / 10 ^ 8 : ℝ) * (gaussianRho1D σ ((z : ℝ) - hV.cExactSuff j zSuff) / σ) ≤ (hV.stepPMF j zSuff z).toReal ∧
    (hV.stepPMF j zSuff z).toReal ≤ (1 + 21 / 10 ^ 8 : ℝ) * (gaussianRho1D σ ((z : ℝ) - hV.cExactSuff j zSuff) / σ) := by
  intro σ
  have hσ23 : (23 / 10 : ℝ) ≤ σ := hV.hσx_ge j
  have hσpos : 0 < σ := by linarith only [hσ23]
  set c := hV.cExactSuff j zSuff
  have hsum_rho : Summable (fun u : ℤ => gaussianRho1D σ ((u : ℝ) - c)) :=
    (summable_gaussianRho1D hσpos (-c)).congr fun u => by dsimp only [gaussianRho1D]; rw [sub_eq_add_neg]
  have hsm := smoothing_1D_bounds hσpos (-c)
  dsimp only at hsm
  have hsm_eq : (∑' u : ℤ, gaussianRho1D σ ((u : ℝ) + (-c))) = ∑' u : ℤ, gaussianRho1D σ ((u : ℝ) - c) :=
    tsum_congr fun u => by rw [← sub_eq_add_neg]
  rw [hsm_eq] at hsm
  have hδ_le : deltaSmooth σ ≤ 2 / 10 ^ 7 :=
    (deltaSmooth_antitone (by norm_num) hσ23).trans (deltaSmooth_lt_one_of_cK le_rfl).1
  unfold deltaSmooth at hδ_le
  have hZrho_lo : σ * (1 - 2 / 10 ^ 7) ≤ ∑' u : ℤ, gaussianRho1D σ ((u : ℝ) - c) :=
    (mul_le_mul_of_nonneg_left (by linarith only [hδ_le]) hσpos.le).trans hsm.1
  have hZrho_hi : (∑' u : ℤ, gaussianRho1D σ ((u : ℝ) - c)) ≤ σ * (1 + 2 / 10 ^ 7) :=
    hsm.2.trans (mul_le_mul_of_nonneg_left (by linarith only [hδ_le]) hσpos.le)
  have hZrho_pos : 0 < ∑' u : ℤ, gaussianRho1D σ ((u : ℝ) - c) :=
    lt_of_lt_of_le (by positivity) hZrho_lo
  have he_lo : (1 - (2 : ℝ) ^ (-39 : ℤ)) ≤ Real.exp (-(59 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) := by
    have h1 := Real.add_one_le_exp (-(59 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ))
    have h2 : (59 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) ≤ (2 : ℝ) ^ (-39 : ℤ) := by norm_num
    linarith only [h1, h2]
  have he_hi : Real.exp ((59 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) ≤ 1 + (2 : ℝ) ^ (-39 : ℤ) := by
    have h1 := Real.exp_bound (x := (59 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) (by norm_num) (n := 2) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, Nat.factorial] at h1
    have h2 := (abs_le.mp h1).2
    rw [abs_of_nonneg (by positivity)] at h2; norm_num at h2
    have h3 : 1 + (59 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ) + ((59 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) ^ 2 ≤ 1 + (2 : ℝ) ^ (-39 : ℤ) := by norm_num
    linarith only [h2, h3]
  have hc_lo : (1 - 21 / 10 ^ 8 : ℝ) ≤ (1 - (2 : ℝ) ^ (-39 : ℤ)) / ((1 + (2 : ℝ) ^ (-39 : ℤ)) * (1 + 2 / 10 ^ 7)) := by norm_num
  have hc_hi : (1 + (2 : ℝ) ^ (-39 : ℤ)) / ((1 - (2 : ℝ) ^ (-39 : ℤ)) * (1 - 2 / 10 ^ 7)) ≤ 1 + 21 / 10 ^ 8 := by norm_num
  unfold stepPMF; split_ifs with hbd
  · set acc : ℤ := ∑ t ∈ Finset.range (d - 1 - j.val), M (j.val + 1 + t) j.val * zSuff.getD t 0
    set z_base : ℤ := acc / (2 ^ 126 : ℤ)
    set c_fp : ℕ := (acc % (2 ^ 126 : ℤ)).toNat / 2 ^ 80
    have hcfp : c_fp < 2 ^ 46 := by
      have h1 : (acc % (2 ^ 126 : ℤ)).toNat < 2 ^ 126 := by
        have hlt := Int.emod_lt_of_pos acc (by positivity : (0 : ℤ) < 2 ^ 126)
        have hnn := Int.emod_nonneg acc (by positivity : (2 ^ 126 : ℤ) ≠ 0)
        exact_mod_cast (by rw [Int.toNat_of_nonneg hnn]; exact hlt : ((acc % (2 ^ 126 : ℤ)).toNat : ℤ) < 2 ^ 126)
      exact Nat.div_lt_of_lt_mul (by exact h1.trans_eq (by norm_num))
    have hfw := klein1DFullWeight_bounds (hV.hσe_ge j) hσ23 (hV.hσrel j)
      (P j.val).hm_j hcfp (hV.hα_lo j) (hV.hα_hi j) (le_trans (Nat.le_add_right _ 2) (hV.hcMax_lo j))
      (hV.hcMax_hi j) z_base c (hV.center_err_of_suff j zSuff hbd)
    set D : ℝ := 4 * (2 : ℝ) ^ (P j.val).m_j * Real.exp (cMaxOf (alphaOf (hV.σ_eff j) (P j.val).m_j))
    set w := klein1DFullWeight (hV.σ_eff j) σ (P j.val).m_j (P j.val).cMaxFp.toNat c_fp z_base c
    have hDpos : 0 < D := by dsimp only [D]; positivity
    have hpt := hfw.2.1
    have hsum_w := hfw.2.2.1
    have hZw_lo : Real.exp (-(59 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) * (∑' u : ℤ, gaussianRho1D σ ((u : ℝ) - c)) ≤ D * ∑' u : ℤ, w u := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      exact (hsum_rho.mul_left _).tsum_le_tsum (fun u => (hpt u).1) (hsum_w.mul_left D)
    have hZw_hi : D * (∑' u : ℤ, w u) ≤ Real.exp ((59 / 100 : ℝ) * (2 : ℝ) ^ (-40 : ℤ)) * (∑' u : ℤ, gaussianRho1D σ ((u : ℝ) - c)) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      exact (hsum_w.mul_left D).tsum_le_tsum (fun u => (hpt u).2) (hsum_rho.mul_left _)
    have hZw_pos : 0 < ∑' u : ℤ, w u :=
      pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (Real.exp_pos _) hZrho_pos) hZw_lo) hDpos.le
    have hw_nn : 0 ≤ w z := le_trans (actual1DAccWeight_nonneg _ _ _ _ _) (hfw.1 z)
    have hcoe : (klein1DFullPMF (hV.σ_eff j) σ (P j.val).m_j (P j.val).cMaxFp.toNat c_fp z_base c hsum_w hZw_pos z).toReal =
        w z / ∑' u : ℤ, w u := ENNReal.toReal_ofReal (div_nonneg hw_nn hZw_pos.le)
    change (1 - 21 / 10 ^ 8 : ℝ) * (gaussianRho1D σ ((z : ℝ) - c) / σ) ≤
        (klein1DFullPMF (hV.σ_eff j) σ (P j.val).m_j (P j.val).cMaxFp.toNat c_fp z_base c _ _ z).toReal ∧
      (klein1DFullPMF (hV.σ_eff j) σ (P j.val).m_j (P j.val).cMaxFp.toNat c_fp z_base c _ _ z).toReal ≤
        (1 + 21 / 10 ^ 8 : ℝ) * (gaussianRho1D σ ((z : ℝ) - c) / σ)
    rw [hcoe, show w z / ∑' u : ℤ, w u = (D * w z) / (D * ∑' u : ℤ, w u) from (mul_div_mul_left _ _ hDpos.ne').symm]
    constructor
    · calc (1 - 21 / 10 ^ 8 : ℝ) * (gaussianRho1D σ ((z : ℝ) - c) / σ)
          ≤ ((1 - (2 : ℝ) ^ (-39 : ℤ)) / ((1 + (2 : ℝ) ^ (-39 : ℤ)) * (1 + 2 / 10 ^ 7))) * (gaussianRho1D σ ((z : ℝ) - c) / σ) :=
            mul_le_mul_of_nonneg_right hc_lo (div_nonneg (Real.exp_pos _).le hσpos.le)
        _ = ((1 - (2 : ℝ) ^ (-39 : ℤ)) * gaussianRho1D σ ((z : ℝ) - c)) / ((1 + (2 : ℝ) ^ (-39 : ℤ)) * (σ * (1 + 2 / 10 ^ 7))) := by
            field_simp [hσpos.ne']
        _ ≤ (D * w z) / (D * ∑' u : ℤ, w u) := by
            refine div_le_div₀ (by positivity)
              ((mul_le_mul_of_nonneg_right he_lo (Real.exp_pos _).le).trans (hpt z).1)
              (mul_pos hDpos hZw_pos)
              (hZw_hi.trans (mul_le_mul he_hi hZrho_hi hZrho_pos.le (by norm_num)))
    · calc (D * w z) / (D * ∑' u : ℤ, w u)
          ≤ ((1 + (2 : ℝ) ^ (-39 : ℤ)) * gaussianRho1D σ ((z : ℝ) - c)) / ((1 - (2 : ℝ) ^ (-39 : ℤ)) * (σ * (1 - 2 / 10 ^ 7))) := by
            refine div_le_div₀ (mul_nonneg (by norm_num) (Real.exp_pos _).le)
              ((hpt z).2.trans (mul_le_mul_of_nonneg_right he_hi (Real.exp_pos _).le))
              (by positivity)
              ((mul_le_mul he_lo hZrho_lo (by positivity) (Real.exp_pos _).le).trans hZw_lo)
        _ = ((1 + (2 : ℝ) ^ (-39 : ℤ)) / ((1 - (2 : ℝ) ^ (-39 : ℤ)) * (1 - 2 / 10 ^ 7))) * (gaussianRho1D σ ((z : ℝ) - c) / σ) := by
            field_simp [hσpos.ne']
        _ ≤ (1 + 21 / 10 ^ 8 : ℝ) * (gaussianRho1D σ ((z : ℝ) - c) / σ) :=
            mul_le_mul_of_nonneg_right hc_hi (div_nonneg (Real.exp_pos _).le hσpos.le)
  · have hcoe : (ideal1DGaussPMF (div_pos hV.hs_pos (hV.hr_pos j)) c z).toReal =
        gaussianRho1D σ ((z : ℝ) - c) / ∑' u : ℤ, gaussianRho1D σ ((u : ℝ) - c) :=
      ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZrho_pos.le)
    rw [hcoe]; constructor
    · calc (1 - 21 / 10 ^ 8 : ℝ) * (gaussianRho1D σ ((z : ℝ) - c) / σ)
          ≤ (1 / (1 + 2 / 10 ^ 7)) * (gaussianRho1D σ ((z : ℝ) - c) / σ) :=
            mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (Real.exp_pos _).le hσpos.le)
        _ = gaussianRho1D σ ((z : ℝ) - c) / (σ * (1 + 2 / 10 ^ 7)) := by field_simp [hσpos.ne']
        _ ≤ gaussianRho1D σ ((z : ℝ) - c) / ∑' u : ℤ, gaussianRho1D σ ((u : ℝ) - c) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le hZrho_pos hZrho_hi
    · calc gaussianRho1D σ ((z : ℝ) - c) / ∑' u : ℤ, gaussianRho1D σ ((u : ℝ) - c)
          ≤ gaussianRho1D σ ((z : ℝ) - c) / (σ * (1 - 2 / 10 ^ 7)) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hZrho_lo
        _ = (1 / (1 - 2 / 10 ^ 7)) * (gaussianRho1D σ ((z : ℝ) - c) / σ) := by field_simp [hσpos.ne']
        _ ≤ (1 + 21 / 10 ^ 8 : ℝ) * (gaussianRho1D σ ((z : ℝ) - c) / σ) :=
            mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (Real.exp_pos _).le hσpos.le)

/-- Full backward coordinate loop `PMF (List ℤ)` mirroring `kleinNDCoordLoop` 1-to-1. -/
noncomputable def loopPMF {d : ℕ} {M : ℕ → ℕ → ℤ} {P : ℕ → KleinCoordParam}
    (hV : KleinNDParamValid d M P) : (rem : ℕ) → rem ≤ d → List ℤ → PMF (List ℤ)
  | 0, _, zSuff => PMF.pure zSuff
  | rem + 1, hle, zSuff =>
      (hV.stepPMF ⟨rem, by omega⟩ zSuff).bind fun zj =>
        hV.loopPMF rem (by omega) (zj :: zSuff)

/-- Exact product formula for `loopPMF`. -/
theorem loopPMF_apply {d : ℕ} {M : ℕ → ℕ → ℤ} {P : ℕ → KleinCoordParam}
    (hV : KleinNDParamValid d M P) :
    ∀ (rem : ℕ) (hle : rem ≤ d) (zSuff zs : List ℤ),
      hV.loopPMF rem hle zSuff zs =
        if zs.length = rem + zSuff.length ∧ zs.drop rem = zSuff then
          ∏ t : Fin rem, hV.stepPMF ⟨t.val, by omega⟩ (zs.drop (t.val + 1)) (zs.getD t.val 0)
        else 0 := by
  intro rem; induction rem with
  | zero =>
    intro hle zSuff zs; unfold loopPMF
    by_cases heq : zs = zSuff
    · subst heq; simp only [PMF.pure_apply_self, Nat.zero_add, List.drop_zero, and_self, ↓reduceIte, Finset.univ_eq_empty, Finset.prod_empty]
    · simp only [PMF.pure_apply_of_ne _ _ heq, Nat.zero_add, List.drop_zero]
      have hnot : ¬(zs.length = zSuff.length ∧ zs = zSuff) := fun h => heq h.2
      simp only [hnot, ↓reduceIte]
  | succ rem ih =>
    intro hle zSuff zs; unfold loopPMF; rw [PMF.bind_apply]
    have hdrop_succ : ∀ zj : ℤ, (zs.length = rem + (zj :: zSuff).length ∧ zs.drop rem = zj :: zSuff) ↔
        (zs.length = (rem + 1) + zSuff.length ∧ zs.drop (rem + 1) = zSuff ∧ zj = zs.getD rem 0) := fun zj => by
      constructor
      · rintro ⟨hlen, hdrop⟩
        have hlt : rem < zs.length := by simp only [List.length_cons] at hlen; omega
        have hcons : zs.drop rem = zs[rem] :: zs.drop (rem + 1) := List.drop_eq_getElem_cons hlt
        rw [hcons, List.cons.injEq] at hdrop
        have hget : zs.getD rem 0 = zs[rem] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact ⟨by simp only [List.length_cons] at hlen; omega, hdrop.2, hdrop.1.symm.trans hget.symm⟩
      · rintro ⟨hlen, hdrop, rfl⟩
        have hlt : rem < zs.length := by omega
        have hget : zs.getD rem 0 = zs[rem] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        refine ⟨by simp only [List.length_cons]; omega, ?_⟩
        rw [List.drop_eq_getElem_cons hlt, hdrop, hget]
    by_cases hcond : zs.length = rem + 1 + zSuff.length ∧ zs.drop (rem + 1) = zSuff
    · simp only [hcond, and_self, ↓reduceIte]
      rw [tsum_eq_single (zs.getD rem 0) (fun zj hne => by
        rw [ih (by omega) (zj :: zSuff) zs]
        have hnot : ¬(zs.length = rem + (zj :: zSuff).length ∧ zs.drop rem = zj :: zSuff) := by
          rw [hdrop_succ zj]; exact fun ⟨_, _, h⟩ => hne h
        simp only [hnot, ↓reduceIte, mul_zero])]
      rw [ih (by omega) (zs.getD rem 0 :: zSuff) zs]
      have hyes : zs.length = rem + (zs.getD rem 0 :: zSuff).length ∧ zs.drop rem = zs.getD rem 0 :: zSuff :=
        (hdrop_succ (zs.getD rem 0)).mpr ⟨hcond.1, hcond.2, rfl⟩
      simp only [hyes, Fin.prod_univ_castSucc, mul_comm]
      congr 1
      simp only [Fin.val_last, hcond.2]
    · simp only [hcond, ↓reduceIte]
      refine (tsum_congr fun zj => ?_).trans tsum_zero
      rw [ih (by omega) (zj :: zSuff) zs]
      have hnot : ¬(zs.length = rem + (zj :: zSuff).length ∧ zs.drop rem = zj :: zSuff) := by
        rw [hdrop_succ zj]; exact fun ⟨h1, h2, _⟩ => hcond ⟨h1, h2⟩
      simp only [hnot, ↓reduceIte, mul_zero]

/-- Untruncated full `d`-dimensional Klein `PMF (Fin d → ℤ)`. -/
noncomputable def fullPMF {d : ℕ} {M : ℕ → ℕ → ℤ} {P : ℕ → KleinCoordParam}
    (hV : KleinNDParamValid d M P) : PMF (Fin d → ℤ) :=
  (hV.loopPMF d le_rfl []).map (fun zs j => zs.getD j.val 0)

theorem fullPMF_apply {d : ℕ} {M : ℕ → ℕ → ℤ} {P : ℕ → KleinCoordParam}
    (hV : KleinNDParamValid d M P) (z : Fin d → ℤ) :
    hV.fullPMF z = ∏ j : Fin d, hV.stepPMF j ((List.ofFn z).drop (j.val + 1)) (z j) := by
  unfold fullPMF; rw [PMF.map_apply]
  rw [tsum_eq_single (List.ofFn z) (fun zs hne => by
    split_ifs with hfun
    · rw [hV.loopPMF_apply d le_rfl [] zs]
      split_ifs with hlen
      · exfalso; apply hne
        apply List.ext_getElem (by simp only [List.length_nil, Nat.add_zero] at hlen; rw [List.length_ofFn]; exact hlen.1)
        intro i hi1 hi2
        have hfi := congrFun hfun ⟨i, by rw [List.length_ofFn] at hi2; exact hi2⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some] at hfi
        rw [List.getElem_ofFn]; exact hfi.symm
      · rfl
    · rfl)]
  have hfn : (fun j : Fin d => (List.ofFn z).getD j.val 0) = z := funext fun j => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp only [j.isLt, ↓reduceDIte, Option.getD_some]
  split_ifs with h
  · rw [hV.loopPMF_apply d le_rfl [] (List.ofFn z)]
    have hcond : (List.ofFn z).length = d + ([] : List ℤ).length ∧ (List.ofFn z).drop d = [] :=
      ⟨by rw [List.length_ofFn, List.length_nil, Nat.add_zero], List.drop_eq_nil_of_le (by rw [List.length_ofFn])⟩
    simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj := congrFun hfn j; rw [hj]
  · exact (h hfn.symm).elim

/-- **Global `DensityRatioBound` for `fullPMF` on ALL of `ℤ^d`:**
`K = ((1 + 21 / 10^8) / (1 - 21 / 10^8)) ^ d` (`≤ 10001 / 10000` for all `d ≤ 65`)! -/
theorem fullPMF_densityRatio {d : ℕ} {M : ℕ → ℕ → ℤ} {P : ℕ → KleinCoordParam}
    (hV : KleinNDParamValid d M P) {Z_ideal : ℝ} (hZ : 0 < Z_ideal) :
    DensityRatioBound
      (fun z : Fin d → ℤ => (hV.fullPMF z).toReal)
      (fun z : Fin d → ℤ => gsGaussianWeight hV.r hV.mu hV.s_top z / Z_ideal)
      (((1 + 21 / 10 ^ 8 : ℝ) / (1 - 21 / 10 ^ 8)) ^ d) := by
  let Pσ : ℝ := ∏ j : Fin d, (hV.s_top / hV.r j)
  have hPσ_pos : 0 < Pσ := Finset.prod_pos fun j _ => div_pos hV.hs_pos (hV.hr_pos j)
  refine ⟨(1 - 21 / 10 ^ 8 : ℝ) ^ d * (Z_ideal / Pσ), (1 + 21 / 10 ^ 8 : ℝ) ^ d * (Z_ideal / Pσ),
    by positivity,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) d) (by positivity),
    le_of_eq (by rw [div_pow]; field_simp [(by norm_num : (1 - 21 / 10 ^ 8 : ℝ) ≠ 0)]), fun z => ?_⟩
  dsimp only
  rw [hV.fullPMF_apply z, ENNReal.toReal_prod, gsGaussianWeight_eq_prod hV.r hV.mu hV.hs_pos.ne' (fun j => (hV.hr_pos j).ne') z]
  have hlo : ∏ j : Fin d, ((1 - 21 / 10 ^ 8 : ℝ) * (gaussianRho1D (hV.s_top / hV.r j) ((z j : ℝ) - kleinCenter hV.mu z j) / (hV.s_top / hV.r j))) ≤
      ∏ j : Fin d, (hV.stepPMF j ((List.ofFn z).drop (j.val + 1)) (z j)).toReal :=
    Finset.prod_le_prod₀ (fun j _ => mul_nonneg (by norm_num) (div_nonneg (Real.exp_pos _).le (div_pos hV.hs_pos (hV.hr_pos j)).le))
      fun j _ => by have h := (hV.stepPMF_bounds j ((List.ofFn z).drop (j.val + 1)) (z j)).1; rwa [hV.cExactSuff_ofFn z j] at h
  have hhi : (∏ j : Fin d, (hV.stepPMF j ((List.ofFn z).drop (j.val + 1)) (z j)).toReal) ≤
      ∏ j : Fin d, ((1 + 21 / 10 ^ 8 : ℝ) * (gaussianRho1D (hV.s_top / hV.r j) ((z j : ℝ) - kleinCenter hV.mu z j) / (hV.s_top / hV.r j))) :=
    Finset.prod_le_prod₀ (fun j _ => ENNReal.toReal_nonneg)
      fun j _ => by have h := (hV.stepPMF_bounds j ((List.ofFn z).drop (j.val + 1)) (z j)).2; rwa [hV.cExactSuff_ofFn z j] at h
  have hprod_lo : (∏ j : Fin d, ((1 - 21 / 10 ^ 8 : ℝ) * (gaussianRho1D (hV.s_top / hV.r j) ((z j : ℝ) - kleinCenter hV.mu z j) / (hV.s_top / hV.r j)))) =
      (1 - 21 / 10 ^ 8 : ℝ) ^ d * (Z_ideal / Pσ) * ((∏ j : Fin d, gaussianRho1D (hV.s_top / hV.r j) ((z j : ℝ) - kleinCenter hV.mu z j)) / Z_ideal) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_div_distrib]
    dsimp only [Pσ]; field_simp [hZ.ne', hPσ_pos.ne']
  have hprod_hi : (∏ j : Fin d, ((1 + 21 / 10 ^ 8 : ℝ) * (gaussianRho1D (hV.s_top / hV.r j) ((z j : ℝ) - kleinCenter hV.mu z j) / (hV.s_top / hV.r j)))) =
      (1 + 21 / 10 ^ 8 : ℝ) ^ d * (Z_ideal / Pσ) * ((∏ j : Fin d, gaussianRho1D (hV.s_top / hV.r j) ((z j : ℝ) - kleinCenter hV.mu z j)) / Z_ideal) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, Finset.prod_div_distrib]
    dsimp only [Pσ]; field_simp [hZ.ne', hPσ_pos.ne']
  exact ⟨hprod_lo ▸ hlo, hprod_hi ▸ hhi⟩

/-- `((1 + 21 / 10^8) / (1 - 21 / 10^8)) ^ d ≤ 10001 / 10000` for all `d ≤ 65`. -/
theorem klein_K_top_le {d : ℕ} (hd : d ≤ 65) :
    ((1 + 21 / 10 ^ 8 : ℝ) / (1 - 21 / 10 ^ 8)) ^ d ≤ 10001 / 10000 := by
  have h1 : (1 + 21 / 10 ^ 8 : ℝ) / (1 - 21 / 10 ^ 8) ≤ 1 + 5 / 10 ^ 7 := by norm_num
  have hpow : ((1 + 21 / 10 ^ 8 : ℝ) / (1 - 21 / 10 ^ 8)) ^ d ≤ (1 + 5 / 10 ^ 7 : ℝ) ^ 65 :=
    (pow_le_pow_left₀ (by norm_num) h1 d).trans (pow_le_pow_right₀ (by norm_num) hd)
  have h2 : (1 + 5 / 10 ^ 7 : ℝ) ^ 2 ≤ 1 + 11 / 10 ^ 7 := by norm_num
  have h4 : (1 + 5 / 10 ^ 7 : ℝ) ^ 4 ≤ 1 + 23 / 10 ^ 7 := by
    rw [show (1 + 5 / 10 ^ 7 : ℝ) ^ 4 = ((1 + 5 / 10 ^ 7 : ℝ) ^ 2) ^ 2 by ring]
    exact (pow_le_pow_left₀ (by positivity) h2 2).trans (by norm_num)
  have h8 : (1 + 5 / 10 ^ 7 : ℝ) ^ 8 ≤ 1 + 47 / 10 ^ 7 := by
    rw [show (1 + 5 / 10 ^ 7 : ℝ) ^ 8 = ((1 + 5 / 10 ^ 7 : ℝ) ^ 4) ^ 2 by ring]
    exact (pow_le_pow_left₀ (by positivity) h4 2).trans (by norm_num)
  have h16 : (1 + 5 / 10 ^ 7 : ℝ) ^ 16 ≤ 1 + 95 / 10 ^ 7 := by
    rw [show (1 + 5 / 10 ^ 7 : ℝ) ^ 16 = ((1 + 5 / 10 ^ 7 : ℝ) ^ 8) ^ 2 by ring]
    exact (pow_le_pow_left₀ (by positivity) h8 2).trans (by norm_num)
  have h32 : (1 + 5 / 10 ^ 7 : ℝ) ^ 32 ≤ 1 + 20 / 10 ^ 6 := by
    rw [show (1 + 5 / 10 ^ 7 : ℝ) ^ 32 = ((1 + 5 / 10 ^ 7 : ℝ) ^ 16) ^ 2 by ring]
    exact (pow_le_pow_left₀ (by positivity) h16 2).trans (by norm_num)
  have h64 : (1 + 5 / 10 ^ 7 : ℝ) ^ 64 ≤ 1 + 41 / 10 ^ 6 := by
    rw [show (1 + 5 / 10 ^ 7 : ℝ) ^ 64 = ((1 + 5 / 10 ^ 7 : ℝ) ^ 32) ^ 2 by ring]
    exact (pow_le_pow_left₀ (by positivity) h32 2).trans (by norm_num)
  have h65 : (1 + 5 / 10 ^ 7 : ℝ) ^ 65 ≤ 10001 / 10000 := by
    rw [pow_succ]; exact (mul_le_mul_of_nonneg_right h64 (by positivity)).trans (by norm_num)
  exact hpow.trans h65

/-- Inductive suffix invariant: every coordinate already drawn satisfied `|z_j - z_base_j| ≤ 3 * 2^16`. -/
private def SuffGood (d : ℕ) (M : ℕ → ℕ → ℤ) (rem : ℕ) (zSuff : List ℤ) : Prop :=
  zSuff.length = d - rem ∧
  ∀ t, t < d - rem →
    let j := rem + t
    let acc : ℤ := ∑ u ∈ Finset.range (d - 1 - j), M (j + 1 + u) j * zSuff.getD (t + 1 + u) 0
    |(zSuff.getD t 0 : ℝ) - ((acc / (2 ^ 126 : ℤ) : ℤ) : ℝ)| ≤ 3 * (2 : ℝ) ^ 16

private theorem suffGood_cons {d rem : ℕ} {M : ℕ → ℕ → ℤ} {zSuff : List ℤ} {zj : ℤ}
    (hrem : rem < d) (hS : SuffGood d M (rem + 1) zSuff)
    (hstep : let acc : ℤ := ∑ u ∈ Finset.range (d - 1 - rem), M (rem + 1 + u) rem * zSuff.getD u 0
      |(zj : ℝ) - ((acc / (2 ^ 126 : ℤ) : ℤ) : ℝ)| ≤ 3 * (2 : ℝ) ^ 16) :
    SuffGood d M rem (zj :: zSuff) := by
  refine ⟨by simp only [List.length_cons]; have := hS.1; omega, fun t ht => ?_⟩
  cases t with
  | zero =>
    simp only [Nat.add_zero, List.getD_cons_zero, Nat.zero_add]
    have hget : ∀ u, (zj :: zSuff).getD (1 + u) 0 = zSuff.getD u 0 := fun u => by
      rw [Nat.add_comm 1 u]; exact List.getD_cons_succ
    simpa only [hget] using hstep
  | succ t =>
    simp only [List.getD_cons_succ]
    have hprev := hS.2 t (by omega)
    have heq1 : rem + (t + 1) = (rem + 1) + t := by omega
    have heq2 : ∀ u, (zj :: zSuff).getD (t + 1 + 1 + u) 0 = zSuff.getD (t + 1 + u) 0 := fun u => by
      rw [show t + 1 + 1 + u = (t + 1 + u) + 1 by omega]; exact List.getD_cons_succ
    simpa only [heq1, heq2] using hprev

/-- Helper extending a suffix `xs` down to index `0`, placing `±3 * 2^16` at coordinate `rem` and `zb` elsewhere. -/
private def buildExtList (d rem : ℕ) (M : ℕ → ℕ → ℤ) : ℕ → List ℤ → List ℤ
  | 0, xs => xs
  | k + 1, xs =>
      let a : ℤ := ∑ t ∈ Finset.range (d - 1 - k), M (k + 1 + t) k * xs.getD t 0
      let zb : ℤ := a / (2 ^ 126 : ℤ)
      let zj : ℤ := if k = rem then (if 0 ≤ zb then zb + 3 * 2 ^ 16 else zb - 3 * 2 ^ 16) else zb
      buildExtList d rem M k (zj :: xs)

private theorem suffGood_ext_bounds {d : ℕ} {M : ℕ → ℕ → ℤ} {P : ℕ → KleinCoordParam}
    (hV : KleinNDParamValid d M P) {rem : ℕ} (hrem : rem < d) {zSuff : List ℤ}
    (hS : SuffGood d M (rem + 1) zSuff) :
    let acc : ℤ := ∑ t ∈ Finset.range (d - 1 - rem), M (rem + 1 + t) rem * zSuff.getD t 0
    let z_base : ℤ := acc / (2 ^ 126 : ℤ)
    (∀ t < d - 1 - rem, |(zSuff.getD t 0 : ℝ)| < (2 : ℝ) ^ 56) ∧
    |(z_base : ℝ)| + 3 * (2 : ℝ) ^ 16 < (2 : ℝ) ^ 56 := by
  intro acc z_base
  have hbuild_spec : ∀ (k : ℕ) (hle : k ≤ rem + 1) (xs : List ℤ),
      SuffGood d M k xs →
      SuffGood d M 0 (buildExtList d rem M k xs) ∧ (buildExtList d rem M k xs).drop k = xs := by
    intro k; induction k with
    | zero => intro _ xs hxs; exact ⟨hxs, by simp only [buildExtList, List.drop_zero]⟩
    | succ k ih =>
      intro hle xs hxs
      unfold buildExtList
      set a : ℤ := ∑ t ∈ Finset.range (d - 1 - k), M (k + 1 + t) k * xs.getD t 0
      set zb : ℤ := a / (2 ^ 126 : ℤ)
      set zj : ℤ := if k = rem then (if 0 ≤ zb then zb + 3 * 2 ^ 16 else zb - 3 * 2 ^ 16) else zb
      have hzj : |(zj : ℝ) - (zb : ℝ)| ≤ 3 * (2 : ℝ) ^ 16 := by
        dsimp only [zj]; split_ifs <;> push_cast <;> norm_num
      have hxs' := suffGood_cons (by omega) hxs hzj
      obtain ⟨hG0, hdrop⟩ := ih (by omega) (zj :: xs) hxs'
      refine ⟨hG0, ?_⟩
      have hdrop1 : (buildExtList d rem M k (zj :: xs)).drop (k + 1) = ((buildExtList d rem M k (zj :: xs)).drop k).drop 1 := by
        rw [List.drop_drop]
      rw [hdrop1, hdrop, List.drop_succ_cons, List.drop_zero]
  obtain ⟨hG0, hdrop⟩ := hbuild_spec (rem + 1) le_rfl zSuff hS
  set zs := buildExtList d rem M (rem + 1) zSuff
  let z : Fin d → ℤ := fun i => zs.getD i.val 0
  have hdraw : ∀ j : Fin d,
      let accj : ℤ := ∑ i ∈ Finset.univ.filter (fun i : Fin d => j < i), M i.val j.val * z i
      |(z j : ℝ) - ((accj / (2 ^ 126 : ℤ) : ℤ) : ℝ)| ≤ 3 * (2 : ℝ) ^ 16 := fun j => by
    have h0 := hG0.2 j.val (by omega)
    simp only [Nat.zero_add] at h0
    have hsum_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin d => j < i), M i.val j.val * z i) =
        ∑ u ∈ Finset.range (d - 1 - j.val), M (j.val + 1 + u) j.val * zs.getD (j.val + 1 + u) 0 := by
      symm
      refine Finset.sum_bij (fun u hu => ⟨j.val + 1 + u, by have := Finset.mem_range.mp hu; omega⟩) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
      · intro u1 _ u2 _ h; simp only [Fin.mk.injEq] at h; omega
      · intro i hi; have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
        exact ⟨i.val - (j.val + 1), Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
      · intro u _; rfl
    simpa only [hsum_eq, z] using h0
  have habs := kleinND_abs_z_lt_two_pow_56_of_negM hV.hd65 M hV.mu z hV.hmu hV.hM hdraw
  have hsuff_eq : ∀ t (ht : t < d - 1 - rem), zSuff.getD t 0 = z ⟨rem + 1 + t, by omega⟩ := fun t ht => by
    dsimp only [z]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← hdrop, List.getElem?_drop]
  constructor
  · intro t ht; rw [hsuff_eq t ht]; exact habs ⟨rem + 1 + t, by omega⟩
  · set z_rem : ℤ := if 0 ≤ z_base then z_base + 3 * 2 ^ 16 else z_base - 3 * 2 ^ 16
    have hz_rem : z ⟨rem, hrem⟩ = z_rem := by
      have hzs_eq : zs = buildExtList d rem M rem (z_rem :: zSuff) := by
        conv_lhs => dsimp only [zs]; rw [buildExtList]
        simp only [↓reduceIte]; rfl
      have hstep : |(z_rem : ℝ) - (z_base : ℝ)| ≤ 3 * (2 : ℝ) ^ 16 := by
        dsimp only [z_rem]; split_ifs <;> push_cast <;> norm_num
      have hdrop_rem : zs.drop rem = z_rem :: zSuff :=
        hzs_eq ▸ (hbuild_spec rem (by omega) (z_rem :: zSuff) (suffGood_cons hrem hS hstep)).2
      have hlt : rem < zs.length := by have := hG0.1; omega
      have hcons := List.drop_eq_getElem_cons hlt
      rw [hdrop_rem, List.cons.injEq] at hcons
      dsimp only [z]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some, ← hcons.1]
    have hrem_abs := habs ⟨rem, hrem⟩
    rw [hz_rem] at hrem_abs
    have hc3216 : ((3 * 2 ^ 16 : ℤ) : ℝ) = 3 * (2 : ℝ) ^ 16 := by norm_num
    dsimp only [z_rem] at hrem_abs
    split_ifs at hrem_abs with hzb0
    · have hzbR : (0 : ℝ) ≤ (z_base : ℝ) := by exact_mod_cast hzb0
      rw [Int.cast_add, hc3216, abs_of_nonneg (by positivity)] at hrem_abs
      rw [abs_of_nonneg hzbR]; exact hrem_abs
    · have hzbR : (z_base : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hzb0)
      rw [Int.cast_sub, hc3216, abs_of_neg (by linarith only [hzbR])] at hrem_abs
      rw [abs_of_neg hzbR]; linarith only [hrem_abs]

/-- Deterministic support lemma: `kleinNDModel` NEVER fails `[-2^56, 2^56)`, so `r.1 = none → r.2 < 5`! -/
theorem kleinNDModel_none_q_lt5 {d : ℕ} {M : ℕ → ℕ → ℤ} {P : ℕ → KleinCoordParam}
    (hV : KleinNDParamValid d M P) (shift q : ℕ) (r : Option (List ℤ) × ℕ)
    (hr : r ∈ support (kleinNDModel d M P shift q)) (hnone : r.1 = none) : r.2 < 5 := by
  have hloop : ∀ (rem : ℕ) (hle : rem ≤ d) (zSuff : List ℤ) (q' : ℕ) (r' : Option (List ℤ) × ℕ),
      SuffGood d M rem zSuff →
      r' ∈ support (kleinNDCoordLoop d M P rem zSuff q') → r'.1 = none → r'.2 < 5 := by
    intro rem; induction rem with
    | zero =>
      intro _ zSuff q' r' _ hr' hn'; simp only [kleinNDCoordLoop, support_pure, Set.mem_singleton_iff] at hr'
      subst hr'; cases hn'
    | succ rem ih =>
      intro hle zSuff q' r' hS hr' hn'
      simp only [kleinNDCoordLoop, support_bind, Set.mem_iUnion] at hr'
      rcases hr' with ⟨res, hres, hr'⟩
      have hzb := (hV.suffGood_ext_bounds (by omega) hS).2
      have h1d := klein1DModel_none_q_lt5 _ hzb q' res hres
      cases h1 : res.1 with
      | none =>
        rw [h1] at hr'; simp only [support_pure, Set.mem_singleton_iff] at hr'
        subst hr'; exact h1d.1 h1
      | some zj =>
        rw [h1] at hr'
        exact ih (by omega) (zj :: zSuff) res.2 r' (suffGood_cons (by omega) hS (h1d.2 zj h1)) hr' hn'
  unfold kleinNDModel at hr; simp only [support_bind, Set.mem_iUnion] at hr
  rcases hr with ⟨r1, hr1, hr⟩
  cases h1 : r1.1 with
  | none =>
    rw [h1] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
    exact hloop d le_rfl [] q r1 ⟨by simp only [List.length_nil, Nat.sub_self], fun _ ht => by omega⟩ hr1 h1
  | some zs =>
    rw [h1] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; cases hnone

/-- **Master Finite-Fuel `kleinNDModel` Coupling (`TV ≤ 2^{-126}`):**
For ANY `[0, 1]`-valued function `f : (Fin d → ℤ) → ℝ` and ANY fuel `q` and shift `shift`:
`topLintegral (kleinNDModel d M P shift q) (none => 0 | some ws => f (fun j => ws.getD j.val 0)) ≤`
`pmfExp (hV.fullPMF.map (fun z j => z j * 2^shift)) f + ENNReal.ofReal (2^{-126})`! -/
theorem kleinNDModel_safeExp_le {d : ℕ} {M : ℕ → ℕ → ℤ} {P : ℕ → KleinCoordParam}
    (hV : KleinNDParamValid d M P) (shift q : ℕ)
    {f : (Fin d → ℤ) → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1) :
    topLintegral (kleinNDModel d M P shift q)
      (fun r => match r.1 with | none => 0 | some ws => f (fun j => ws.getD j.val 0)) ≤
      pmfExp (hV.fullPMF.map (fun z j => z j * (2 ^ shift : ℤ))) f + ENNReal.ofReal ((2 : ℝ) ^ (-126 : ℤ)) := by
  let g : List ℤ → ℝ := fun zs => f (fun j => zs.getD j.val 0 * (2 ^ shift : ℤ))
  have hg0 : ∀ zs, 0 ≤ g zs := fun _ => hf0 _
  have hg1 : ∀ zs, g zs ≤ 1 := fun _ => hf1 _
  have hloop : ∀ (rem : ℕ) (hle : rem ≤ d) (zSuff : List ℤ) (q' : ℕ),
      SuffGood d M rem zSuff →
      topLintegral (kleinNDCoordLoop d M P rem zSuff q')
        (fun r => match r.1 with | none => 0 | some zs => g zs) ≤
        pmfExp (hV.loopPMF rem hle zSuff) g + ENNReal.ofReal ((rem : ℝ) * (2 : ℝ) ^ (-133 : ℤ)) := by
    intro rem; induction rem with
    | zero =>
      intro _ zSuff q' _
      simp only [kleinNDCoordLoop, loopPMF, topLintegral_pure, pmfExp_pure, Nat.cast_zero, zero_mul, ENNReal.ofReal_zero, add_zero, le_refl]
    | succ rem ih =>
      intro hle zSuff q' hS
      have hrem : rem < d := by omega
      set j : Fin d := ⟨rem, hrem⟩
      set acc : ℤ := ∑ t ∈ Finset.range (d - 1 - rem), M (rem + 1 + t) rem * zSuff.getD t 0
      set z_base : ℤ := acc / (2 ^ 126 : ℤ)
      set c_fp : ℕ := (acc % (2 ^ 126 : ℤ)).toNat / 2 ^ 80
      obtain ⟨hbd_suff, hzb⟩ := hV.suffGood_ext_bounds hrem hS
      have hcfp : c_fp < 2 ^ 46 := by
        have h1 : (acc % (2 ^ 126 : ℤ)).toNat < 2 ^ 126 := by
          have hlt := Int.emod_lt_of_pos acc (by positivity : (0 : ℤ) < 2 ^ 126)
          have hnn := Int.emod_nonneg acc (by positivity : (2 ^ 126 : ℤ) ≠ 0)
          exact_mod_cast (by rw [Int.toNat_of_nonneg hnn]; exact hlt : ((acc % (2 ^ 126 : ℤ)).toNat : ℤ) < 2 ^ 126)
        exact Nat.div_lt_of_lt_mul (by exact h1.trans_eq (by norm_num))
      let ψ : ℤ → ℝ := fun zj => min 1 ((pmfExp (hV.loopPMF rem (by omega) (zj :: zSuff)) g).toReal)
      have hψ0 : ∀ zj, 0 ≤ ψ zj := fun _ => le_min zero_le_one ENNReal.toReal_nonneg
      have hψ1 : ∀ zj, ψ zj ≤ 1 := fun _ => min_le_left _ _
      have hψ_eq : ∀ zj, ENNReal.ofReal (ψ zj) = pmfExp (hV.loopPMF rem (by omega) (zj :: zSuff)) g := fun zj => by
        have hle1 : pmfExp (hV.loopPMF rem (by omega) (zj :: zSuff)) g ≤ 1 :=
          (pmfExp_mono _ hg1).trans (by rw [pmfExp_const, ENNReal.ofReal_one])
        have hne : pmfExp (hV.loopPMF rem (by omega) (zj :: zSuff)) g ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle1
        have hto1 : (pmfExp (hV.loopPMF rem (by omega) (zj :: zSuff)) g).toReal ≤ 1 :=
          ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa only [ENNReal.ofReal_one] using hle1)
        dsimp only [ψ]; rw [min_eq_right hto1, ENNReal.ofReal_toReal hne]
      let remErr : ℝ := (rem : ℝ) * (2 : ℝ) ^ (-133 : ℤ)
      have hbind1 : topLintegral (kleinNDCoordLoop d M P (rem + 1) zSuff q')
          (fun r => match r.1 with | none => 0 | some zs => g zs) ≤
          topLintegral (klein1DModel (P rem) c_fp z_base q') (fun res => match res.1 with | none => 0 | some zj => ψ zj) +
            ENNReal.ofReal remErr := by
        unfold kleinNDCoordLoop; dsimp only; rw [topLintegral_bind]
        have hstep : ∀ res ∈ support (klein1DModel (P rem) c_fp z_base q'),
            topLintegral (match res.1 with | none => pure (none, res.2) | some zj => kleinNDCoordLoop d M P rem (zj :: zSuff) res.2)
              (fun r => match r.1 with | none => 0 | some zs => g zs) ≤
            ENNReal.ofReal (match res.1 with | none => 0 | some zj => ψ zj) + ENNReal.ofReal remErr := fun res hres => by
          cases h1 : res.1 with
          | none => simp only [topLintegral_pure, ENNReal.ofReal_zero, zero_add, zero_le]
          | some zj =>
            have h1d := (klein1DModel_none_q_lt5 _ hzb q' res hres).2 zj h1
            rw [hψ_eq zj]; exact ih (by omega) (zj :: zSuff) res.2 (suffGood_cons hrem hS h1d)
        let _ : MeasurableSpace (Option ℤ × ℕ) := ⊤
        have : DiscreteMeasurableSpace (Option ℤ × ℕ) := ⟨fun _ => trivial⟩
        have hae : ∀ᵐ res ∂𝒟[klein1DModel (P rem) c_fp z_base q'],
            topLintegral (match res.1 with | none => pure (none, res.2) | some zj => kleinNDCoordLoop d M P rem (zj :: zSuff) res.2)
              (fun r => match r.1 with | none => 0 | some zs => g zs) ≤
            ENNReal.ofReal (match res.1 with | none => 0 | some zj => ψ zj) + ENNReal.ofReal remErr :=
          evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete hstep
        calc _ ≤ ∫⁻ res, (ENNReal.ofReal (match res.1 with | none => 0 | some zj => ψ zj) + ENNReal.ofReal remErr) ∂𝒟[klein1DModel (P rem) c_fp z_base q'] :=
              lintegral_mono_ae hae
          _ = topLintegral (klein1DModel (P rem) c_fp z_base q') (fun res => match res.1 with | none => 0 | some zj => ψ zj) +
              ENNReal.ofReal remErr := by
              rw [lintegral_add_right _ measurable_const, lintegral_const, MeasureTheory.measure_univ, mul_one]; rfl
      have h1d_exp := klein1DModel_expect_le (hV.hσe_ge j) hcfp (hV.hinv j) (hV.hα_lo j) (hV.hα_hi j)
        (hV.hcMax_lo j) (hV.hcMax_hi j) z_base hψ0 hψ1 q'
      have hfw := klein1DFullWeight_bounds (hV.hσe_ge j) (hV.hσx_ge j) (hV.hσrel j)
        (P j.val).hm_j hcfp (hV.hα_lo j) (hV.hα_hi j) (le_trans (Nat.le_add_right _ 2) (hV.hcMax_lo j))
        (hV.hcMax_hi j) z_base (hV.cExactSuff j zSuff) (hV.center_err_of_suff j zSuff hbd_suff)
      set w := klein1DFullWeight (hV.σ_eff j) (hV.s_top / hV.r j) (P j.val).m_j (P j.val).cMaxFp.toNat c_fp z_base (hV.cExactSuff j zSuff)
      set wa := fun z : ℤ => actual1DAccWeight (hV.σ_eff j) (P j.val).m_j (P j.val).cMaxFp.toNat c_fp ((pow2GeomIndex (P j.val).m_j).symm (z - z_base))
      have hZa_ge : (3929 / 10000 : ℝ) ≤ actual1DPAcc (P j.val) c_fp z_base :=
        (actual1DPAcc_ge_3929 ⟨hV.σ_eff j, hV.hσe_ge j, hV.hinv j, hV.hα_lo j, hV.hα_hi j, hV.hcMax_lo j, hV.hcMax_hi j⟩ hcfp z_base).1
      have hZa_eq : (∑' z : ℤ, wa z) = actual1DPAcc (P j.val) c_fp z_base := by
        have h := bv64_actual1D_sum_eq (hV.hσe_ge j) hcfp (hV.hinv j) (hV.hcMax_lo j) z_base (fun _ => 1)
        simp only [mul_one] at h; rw [← h, actual1DPAcc]
      generalize hZa_def : actual1DPAcc (P j.val) c_fp z_base = Za at h1d_exp hZa_ge hZa_eq
      set Zw := ∑' z : ℤ, w z
      have hZa_pos : 0 < Za := by linarith only [hZa_ge]
      have hsum_w : Summable w := hfw.2.2.1
      have hsum_wa : Summable wa := Summable.of_nonneg_of_le (fun _ => actual1DAccWeight_nonneg _ _ _ _ _) hfw.1 hsum_w
      have hZw_ge_Za : Za ≤ Zw := hZa_eq ▸ hsum_wa.tsum_le_tsum hfw.1 hsum_w
      have hZw_pos : 0 < Zw := lt_of_lt_of_le hZa_pos hZw_ge_Za
      have hΔ_le : Zw - Za ≤ (2 : ℝ) ^ (-135 : ℤ) := by
        rw [← hZa_eq, ← hsum_w.tsum_sub hsum_wa]; exact hfw.2.2.2
      have hsum_wψ : Summable (fun z : ℤ => w z * ψ z) :=
        hsum_w.of_nonneg_of_le (fun z => mul_nonneg (le_trans (actual1DAccWeight_nonneg _ _ _ _ _) (hfw.1 z)) (hψ0 z))
          (fun z => mul_le_of_le_one_right (le_trans (actual1DAccWeight_nonneg _ _ _ _ _) (hfw.1 z)) (hψ1 z))
      have hsum_waψ : Summable (fun z : ℤ => wa z * ψ z) :=
        hsum_wψ.of_nonneg_of_le (fun z => mul_nonneg (actual1DAccWeight_nonneg _ _ _ _ _) (hψ0 z))
          (fun z => mul_le_mul_of_nonneg_right (hfw.1 z) (hψ0 z))
      have hreal_step : (∑' z : ℤ, wa z * ψ z) / Za ≤ (∑' z : ℤ, w z * ψ z) / Zw + (2 : ℝ) ^ (-133 : ℤ) := by
        have hnum_le : (∑' z : ℤ, wa z * ψ z) ≤ ∑' z : ℤ, w z * ψ z :=
          hsum_waψ.tsum_le_tsum (fun z => mul_le_mul_of_nonneg_right (hfw.1 z) (hψ0 z)) hsum_wψ
        have hwψ_le_Zw : (∑' z : ℤ, w z * ψ z) ≤ Zw :=
          hsum_wψ.tsum_le_tsum (fun z => mul_le_of_le_one_right (le_trans (actual1DAccWeight_nonneg _ _ _ _ _) (hfw.1 z)) (hψ1 z)) hsum_w
        have hdiff_eq : (∑' z : ℤ, w z * ψ z) / Za - (∑' z : ℤ, w z * ψ z) / Zw =
            ((∑' z : ℤ, w z * ψ z) / Zw) * ((Zw - Za) / Za) := by field_simp [hZa_pos.ne', hZw_pos.ne']
        have hfrac1 : (∑' z : ℤ, w z * ψ z) / Zw ≤ 1 := (div_le_one hZw_pos).mpr hwψ_le_Zw
        have hfrac2 : (Zw - Za) / Za ≤ (2 : ℝ) ^ (-133 : ℤ) := by
          rw [div_le_iff₀ hZa_pos]
          have h4 : (2 : ℝ) ^ (-135 : ℤ) ≤ (2 : ℝ) ^ (-133 : ℤ) * (3929 / 10000 : ℝ) := by
            rw [show (-135 : ℤ) = -133 + (-2) by decide, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
            exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
          exact hΔ_le.trans (h4.trans (mul_le_mul_of_nonneg_left hZa_ge (by positivity)))
        have hprod : ((∑' z : ℤ, w z * ψ z) / Zw) * ((Zw - Za) / Za) ≤ (2 : ℝ) ^ (-133 : ℤ) :=
          (mul_le_of_le_one_left (div_nonneg (by linarith only [hZw_ge_Za]) hZa_pos.le) hfrac1).trans hfrac2
        have hdiv_le : (∑' z : ℤ, wa z * ψ z) / Za ≤ (∑' z : ℤ, w z * ψ z) / Za :=
          div_le_div_of_nonneg_right hnum_le hZa_pos.le
        calc (∑' z : ℤ, wa z * ψ z) / Za ≤ (∑' z : ℤ, w z * ψ z) / Za := hdiv_le
          _ = (∑' z : ℤ, w z * ψ z) / Zw + ((∑' z : ℤ, w z * ψ z) / Zw) * ((Zw - Za) / Za) := by
              rw [← hdiff_eq]; ring
          _ ≤ (∑' z : ℤ, w z * ψ z) / Zw + (2 : ℝ) ^ (-133 : ℤ) := add_le_add_right hprod _
      have hpmf_eq : ENNReal.ofReal ((∑' z : ℤ, w z * ψ z) / Zw) = pmfExp (hV.stepPMF j zSuff) ψ := by
        have hstep_z : ∀ z : ℤ, hV.stepPMF j zSuff z = ENNReal.ofReal (w z / Zw) := fun z =>
          hV.stepPMF_apply_of_bd j zSuff hbd_suff z
        have heq_t : ∀ z : ℤ, hV.stepPMF j zSuff z * ENNReal.ofReal (ψ z) = ENNReal.ofReal (w z * ψ z / Zw) := fun z => by
          rw [hstep_z z, ← ENNReal.ofReal_mul (div_nonneg (le_trans (actual1DAccWeight_nonneg _ _ _ _ _) (hfw.1 z)) hZw_pos.le), mul_div_right_comm]
        unfold pmfExp
        simp_rw [heq_t]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => div_nonneg (mul_nonneg (le_trans (actual1DAccWeight_nonneg _ _ _ _ _) (hfw.1 z)) (hψ0 z)) hZw_pos.le)
            (hsum_wψ.div_const Zw), tsum_div_const]
      have hloop_eq : pmfExp (hV.loopPMF (rem + 1) hle zSuff) g = pmfExp (hV.stepPMF j zSuff) ψ := by
        unfold loopPMF; rw [pmfExp_bind]
        change (∑' zj, (hV.stepPMF j zSuff) zj * pmfExp (hV.loopPMF rem (by omega) (zj :: zSuff)) g) =
            ∑' zj, (hV.stepPMF j zSuff) zj * ENNReal.ofReal (ψ zj)
        exact tsum_congr fun zj => by rw [hψ_eq zj]
      calc _ ≤ topLintegral (klein1DModel (P rem) c_fp z_base q') (fun res => match res.1 with | none => 0 | some zj => ψ zj) + ENNReal.ofReal remErr := hbind1
        _ ≤ ENNReal.ofReal ((∑' z : ℤ, wa z * ψ z) / Za) + ENNReal.ofReal remErr := add_le_add_left h1d_exp _
        _ ≤ ENNReal.ofReal ((∑' z : ℤ, w z * ψ z) / Zw + (2 : ℝ) ^ (-133 : ℤ)) + ENNReal.ofReal remErr :=
            add_le_add_left (ENNReal.ofReal_le_ofReal hreal_step) _
        _ = pmfExp (hV.loopPMF (rem + 1) hle zSuff) g + (ENNReal.ofReal ((2 : ℝ) ^ (-133 : ℤ)) + ENNReal.ofReal remErr) := by
            rw [ENNReal.ofReal_add (div_nonneg (tsum_nonneg fun z => mul_nonneg (le_trans (actual1DAccWeight_nonneg _ _ _ _ _) (hfw.1 z)) (hψ0 z)) hZw_pos.le) (by positivity),
                hpmf_eq, ← hloop_eq, add_assoc]
        _ = pmfExp (hV.loopPMF (rem + 1) hle zSuff) g + ENNReal.ofReal (((rem + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-133 : ℤ)) := by
            have hadd : ENNReal.ofReal ((2 : ℝ) ^ (-133 : ℤ)) + ENNReal.ofReal remErr =
                ENNReal.ofReal (((rem + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-133 : ℤ)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by dsimp only [remErr]; positivity)]
              exact congrArg ENNReal.ofReal (by dsimp only [remErr]; push_cast; ring)
            rw [hadd]
  unfold kleinNDModel; rw [topLintegral_bind]
  let _ : MeasurableSpace (Option (List ℤ) × ℕ) := ⊤
  have : DiscreteMeasurableSpace (Option (List ℤ) × ℕ) := ⟨fun _ => trivial⟩
  have h1 : (∫⁻ r1, topLintegral (match r1.1 with | none => pure (none, r1.2) | some zs => pure (some (zs.map (fun z => z * (2 ^ shift : ℤ))), r1.2))
      (fun r => match r.1 with | none => 0 | some ws => f (fun j => ws.getD j.val 0)) ∂𝒟[kleinNDCoordLoop d M P d [] q]) ≤
      topLintegral (kleinNDCoordLoop d M P d [] q) (fun r => match r.1 with | none => 0 | some zs => g zs) := by
    change (∫⁻ r1, _ ∂𝒟[_]) ≤ ∫⁻ r1, _ ∂𝒟[_]
    refine lintegral_mono_ae (evalDist.ae_of_forall_mem_support _ _ MeasurableSet.of_discrete fun r1 hr1 => ?_)
    rcases r1 with ⟨_ | zs, q1⟩
    · simp only [topLintegral_pure, le_refl]
    · simp only [topLintegral_pure]
      have hlen := (kleinNDCoordLoop_support d M P d [] q (some zs, q1) hr1).2 zs rfl
      simp only [List.length_nil, Nat.add_zero] at hlen
      have hmap : (fun j : Fin d => (zs.map (fun z => z * (2 ^ shift : ℤ))).getD j.val 0) =
          (fun j : Fin d => zs.getD j.val 0 * (2 ^ shift : ℤ)) := funext fun j => by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [List.length_map, hlen.1]; exact j.isLt),
            List.getElem?_eq_getElem (by rw [hlen.1]; exact j.isLt), Option.getD_some, Option.getD_some, List.getElem_map]
      rw [hmap]
  have h2 := hloop d le_rfl [] q ⟨by simp only [List.length_nil, Nat.sub_self], fun _ ht => by omega⟩
  have hpmf_map : pmfExp (hV.fullPMF.map (fun z j => z j * (2 ^ shift : ℤ))) f = pmfExp (hV.loopPMF d le_rfl []) g := by
    unfold fullPMF; rw [pmfExp_map, pmfExp_map]
  have hd_err : (d : ℝ) * (2 : ℝ) ^ (-133 : ℤ) ≤ (2 : ℝ) ^ (-126 : ℤ) := by
    have hd65 : (d : ℝ) ≤ 65 := by exact_mod_cast hV.hd65
    have h128 : (65 : ℝ) * (2 : ℝ) ^ (-133 : ℤ) ≤ (2 : ℝ) ^ (-126 : ℤ) := by
      rw [show (-126 : ℤ) = -133 + 7 by decide, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
      exact mul_le_mul_of_nonneg_left (by norm_num : (65 : ℝ) ≤ (2 : ℝ) ^ (7 : ℤ)) (zpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
    exact (mul_le_mul_of_nonneg_right hd65 (by positivity)).trans h128
  exact (h1.trans h2).trans (by rw [hpmf_map]; exact add_le_add_right (ENNReal.ofReal_le_ofReal hd_err) _)

/-- Scaled `[0, 2]`-valued corollary of `kleinNDModel_safeExp_le` (for clean additive-credit coupling!). -/
theorem kleinNDModel_safeExp_le_two {d : ℕ} {M : ℕ → ℕ → ℤ} {P : ℕ → KleinCoordParam}
    (hV : KleinNDParamValid d M P) (shift q : ℕ)
    {f : (Fin d → ℤ) → ℝ} (hf0 : ∀ z, 0 ≤ f z) (hf2 : ∀ z, f z ≤ 2) :
    topLintegral (kleinNDModel d M P shift q)
      (fun r => match r.1 with | none => 0 | some ws => f (fun j => ws.getD j.val 0)) ≤
      pmfExp (hV.fullPMF.map (fun z j => z j * (2 ^ shift : ℤ))) f + ENNReal.ofReal ((2 : ℝ) ^ (-125 : ℤ)) := by
  have hhalf := hV.kleinNDModel_safeExp_le shift q (f := fun z => f z / 2)
    (fun z => div_nonneg (hf0 z) (by norm_num)) (fun z => by linarith only [hf2 z])
  have hmul : ENNReal.ofReal (2 : ℝ) * topLintegral (kleinNDModel d M P shift q)
      (fun r => match r.1 with | none => 0 | some ws => f (fun j => ws.getD j.val 0) / 2) ≤
      ENNReal.ofReal (2 : ℝ) * (pmfExp (hV.fullPMF.map (fun z j => z j * (2 ^ shift : ℤ))) (fun z => f z / 2) +
        ENNReal.ofReal ((2 : ℝ) ^ (-126 : ℤ))) := by gcongr
  have hlhs : ENNReal.ofReal (2 : ℝ) * topLintegral (kleinNDModel d M P shift q)
        (fun r => match r.1 with | none => 0 | some ws => f (fun j => ws.getD j.val 0) / 2) =
      topLintegral (kleinNDModel d M P shift q)
        (fun r => match r.1 with | none => 0 | some ws => f (fun j => ws.getD j.val 0)) := by
    let _ : MeasurableSpace (Option (List ℤ) × ℕ) := ⊤
    have : DiscreteMeasurableSpace (Option (List ℤ) × ℕ) := ⟨fun _ => trivial⟩
    change ENNReal.ofReal 2 * (∫⁻ r, _ ∂𝒟[_]) = ∫⁻ r, _ ∂𝒟[_]
    rw [← lintegral_const_mul _ Measurable.of_discrete]
    refine lintegral_congr fun r => ?_
    rcases r with ⟨_ | ws, q1⟩
    · simp only [ENNReal.ofReal_zero, mul_zero]
    · dsimp only
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_div_cancel₀ _ (by norm_num)]
  have hrhs : ENNReal.ofReal (2 : ℝ) * (pmfExp (hV.fullPMF.map (fun z j => z j * (2 ^ shift : ℤ))) (fun z => f z / 2) +
        ENNReal.ofReal ((2 : ℝ) ^ (-126 : ℤ))) =
      pmfExp (hV.fullPMF.map (fun z j => z j * (2 ^ shift : ℤ))) f + ENNReal.ofReal ((2 : ℝ) ^ (-125 : ℤ)) := by
    rw [mul_add, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (2 : ℝ) * (2 : ℝ) ^ (-126 : ℤ) = (2 : ℝ) ^ (-125 : ℤ) by
          rw [show (-125 : ℤ) = 1 + (-126) by decide, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]]
    refine congrArg (· + _) ?_
    unfold pmfExp; rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_div_cancel₀ _ (by norm_num)]
  rwa [hlhs, hrhs] at hmul

end KleinNDParamValid
end Submission.Tower
