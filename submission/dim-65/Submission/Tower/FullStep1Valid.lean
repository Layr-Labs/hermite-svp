import Submission.Tower.FullStep1ValidKlein

/-!
# Complete Pure-Math Step 1 Outcome Validity (`FullStep1Valid`)

Second half of the Step-1 pure-math validity bridge (kept modular & `≤ 750` lines), exporting:
1. **`step1Ready_babai_valid`:** Proves `∑ |v_j| ≤ 2^60` via backward substitution and Babai
   non-overflow / encode-decode round-trip via `InitMath.initParams_nonoverflow_and_bound`.
2. **`step1Ready_short_complete`:** Proves `step3IsShortPure ... w = true` completeness from
   `FPTSq65.certifiedTSq_ge`.
3. **`fullStep1_outcome_valid`:** Master theorem proving `FullProgramProbPrime.Step1OutcomeValid`
   for `fullStep1Outcome` across `.hit`, `.abort`, and `.ready`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace Submission.Tower

open scoped BigOperators Matrix
open Real
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0 Submission.Babai Submission.Klein
open Submission.Math.ProthPrimes Submission.Math.SuperlatticeStep1
open Submission.Math.GaussianPoisson Submission.Math.Klein1D Submission.Math.KleinND
open Submission.Step0.UVecDim65Cert

-- =====================================================================
-- Section 1: Babai Non-Overflow & `∑ |v_j| ≤ 2^60` (`step1Ready_babai_valid`)
-- =====================================================================

private theorem geom_sum_1501 (n : Nat) :
    (501 / 1000 : ℝ) * ∑ t ∈ Finset.range n, (1501 / 1000 : ℝ) ^ t = (1501 / 1000 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, sub_self]
  | succ k ihk => rw [Finset.sum_range_succ, mul_add, ihk, pow_succ]; ring

private theorem natAbs_cast_eq_abs_real (x : ℤ) : ((x.natAbs : Nat) : ℝ) = |(x : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- Backward-substitution bound on `∑ |v_j|` for `|μ_{i,j}| ≤ 501/1000` and `|gsCoord r mu v j| ≤ C`. -/
private theorem backsub_abs_sum_le {m : Nat} (hm65 : m ≤ 65)
    {r : Fin m → ℝ} {mu : Fin m → Fin m → ℝ} {v : Fin m → ℤ} {C : ℝ}
    (hC : 0 ≤ C) (hr : ∀ j : Fin m, (1 : ℝ) / 1240 ≤ r j)
    (hmu : ∀ i j : Fin m, j < i → |mu i j| ≤ 501 / 1000)
    (hgs : ∀ j : Fin m, |gsCoord r mu v j| ≤ C) :
    (∑ j : Fin m, (v j).natAbs) ≤ Nat.floor (3 * (1501 / 1000 : ℝ) ^ 64 * (1240 * C)) + 1 := by
  have hpt : ∀ d (j : Fin m), m - 1 - j.val = d → |(v j : ℝ)| ≤ (1501 / 1000 : ℝ) ^ d * (1240 * C) := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro j hd
      have hcoord : (v j : ℝ) = gsCoord r mu v j / r j -
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i), mu i j * (v i : ℝ) := by
        unfold gsCoord; have hrp : (0 : ℝ) < r j := lt_of_lt_of_le (by norm_num) (hr j)
        field_simp [hrp.ne']; ring
      have h1 : |gsCoord r mu v j / r j| ≤ 1240 * C := by
        rw [abs_div, abs_of_pos (lt_of_lt_of_le (by norm_num) (hr j)), div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hr j))]
        have := mul_le_mul_of_nonneg_right (hr j) (show 0 ≤ 1240 * C by positivity)
        have h2 : (1 : ℝ) / 1240 * (1240 * C) = C := by ring
        linarith only [hgs j, this, h2]
      have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i), |mu i j * (v i : ℝ)| ≤
          (501 / 1000 : ℝ) * (1240 * C) * ∑ t ∈ Finset.range d, (1501 / 1000 : ℝ) ^ t := by
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i), |mu i j * (v i : ℝ)|
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i),
                (501 / 1000 : ℝ) * ((1501 / 1000 : ℝ) ^ (m - 1 - i.val) * (1240 * C)) :=
              Finset.sum_le_sum fun i hi => by
                have hji : j < i := (Finset.mem_filter.mp hi).2
                rw [abs_mul]
                exact mul_le_mul (hmu i j hji) (ih (m - 1 - i.val) (by have := Fin.lt_def.mp hji; omega) i rfl)
                  (abs_nonneg _) (by norm_num)
          _ = (501 / 1000 : ℝ) * (1240 * C) *
                ∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i), (1501 / 1000 : ℝ) ^ (m - 1 - i.val) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = (501 / 1000 : ℝ) * (1240 * C) * ∑ t ∈ Finset.range d, (1501 / 1000 : ℝ) ^ t := by
              congr 1
              refine Finset.sum_bij (fun i _ => m - 1 - i.val)
                (fun i hi => Finset.mem_range.mpr (by have := Fin.lt_def.mp (Finset.mem_filter.mp hi).2; omega))
                (fun a _ b _ h => Fin.ext (by have := a.isLt; have := b.isLt; omega))
                (fun t ht => ⟨⟨m - 1 - t, by have := Finset.mem_range.mp ht; have := j.isLt; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by have := Finset.mem_range.mp ht; have := j.isLt; dsimp only; omega)⟩,
                  by have := Finset.mem_range.mp ht; have := j.isLt; dsimp only; omega⟩)
                (fun _ _ => rfl)
      have hgeom := geom_sum_1501 d
      have htri : |(v j : ℝ)| ≤ |gsCoord r mu v j / r j| +
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => j < i), |mu i j * (v i : ℝ)| := by
        rw [hcoord]; exact (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      have hsum' : (501 / 1000 : ℝ) * (1240 * C) * ∑ t ∈ Finset.range d, (1501 / 1000 : ℝ) ^ t =
          ((1501 / 1000 : ℝ) ^ d - 1) * (1240 * C) := by
        rw [← hgeom]; ring
      linarith only [htri, h1, hsum, hsum']
  have hsum_R : ((∑ j : Fin m, (v j).natAbs : Nat) : ℝ) ≤ 3 * (1501 / 1000 : ℝ) ^ 64 * (1240 * C) := by
    rw [Nat.cast_sum]
    have h1 : ∑ j : Fin m, ((v j).natAbs : ℝ) ≤ ∑ j : Fin m, (1501 / 1000 : ℝ) ^ (m - 1 - j.val) * (1240 * C) :=
      Finset.sum_le_sum fun j _ => by
        rw [natAbs_cast_eq_abs_real]
        exact hpt (m - 1 - j.val) j rfl
    have h2 : ∑ j : Fin m, (1501 / 1000 : ℝ) ^ (m - 1 - j.val) = ∑ t ∈ Finset.range m, (1501 / 1000 : ℝ) ^ t :=
      Finset.sum_bij (fun j _ => m - 1 - j.val)
        (fun j _ => Finset.mem_range.mpr (by have := j.isLt; omega))
        (fun a _ b _ h => Fin.ext (by have := a.isLt; have := b.isLt; omega))
        (fun t ht => ⟨⟨m - 1 - t, by have := Finset.mem_range.mp ht; omega⟩, Finset.mem_univ _, by have := Finset.mem_range.mp ht; dsimp only; omega⟩)
        (fun _ _ => rfl)
    have h3 := geom_sum_1501 m
    have h4 : ∑ t ∈ Finset.range m, (1501 / 1000 : ℝ) ^ t ≤ 3 * (1501 / 1000 : ℝ) ^ 64 := by
      have hm_le : (1501 / 1000 : ℝ) ^ m ≤ (1501 / 1000 : ℝ) ^ 65 :=
        pow_le_pow_right₀ (by norm_num) hm65
      have h65 : (1501 / 1000 : ℝ) ^ 65 = (1501 / 1000 : ℝ) * (1501 / 1000 : ℝ) ^ 64 := by rw [pow_succ']
      have hpos64 : (0 : ℝ) ≤ (1501 / 1000 : ℝ) ^ 64 := by positivity
      linarith only [h3, hm_le, h65, hpos64]
    calc ∑ j : Fin m, ((v j).natAbs : ℝ)
        ≤ (∑ j : Fin m, (1501 / 1000 : ℝ) ^ (m - 1 - j.val)) * (1240 * C) := by rw [Finset.sum_mul]; exact h1
      _ ≤ (3 * (1501 / 1000 : ℝ) ^ 64) * (1240 * C) := mul_le_mul_of_nonneg_right (h2 ▸ h4) (by positivity)
  have hlt : ((∑ j : Fin m, (v j).natAbs : Nat) : ℝ) < ((Nat.floor (3 * (1501 / 1000 : ℝ) ^ 64 * (1240 * C)) + 1 : Nat) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact lt_of_le_of_lt hsum_R (Nat.lt_floor_add_one _)
  exact Nat.le_of_lt (by exact_mod_cast hlt)

/-- Proves Babai non-overflow + `∑ |v_j| ≤ 2^60` across all tower levels `1 ≤ l ≤ towerLevels isHeavy`. -/
theorem step1Ready_babai_valid {p k m detSqFp32 pIdx s0Fp32 l : Nat} {isHeavy : Bool}
    {psi : List Nat} {basis : Basis k}
    {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {η_s0 : ℝ} {sf : State}
    (hpIdx : pIdx < 144)
    (hM : Step0MathData k m detSqFp32 basis B_act D_s0 η_s0)
    (hs0Light : (dimParams m).s0LightFp32 ≤ s0Fp32)
    (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hl1 : 1 ≤ l) (hlL : l ≤ towerLevels isHeavy)
    (hRd : let regs := dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN
      let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
      let sp := Nat.log2 e.val - 3
      let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
      Step1ReadyDet regs.scratch.1 k m sp e.val detSqFp32 sTopSq (certifiedTSq m 384 D_s0)
        B_act (fullStep1BInit B_act m e.val psi) sf)
    (hCsCap : let regs := dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN
      let sb := regs.scratch.1
      let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
      let sp := Nat.log2 e.val - 3
      let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
      let Dfn : Nat → Nat := fun j => getU sf (dEntryAddr sb j) 14
      let dShift := dBabaiShift sTopSq Dfn m
      (2 * (sTopSq * 2 ^ 352)) / 2 ^ dShift < 2 ^ 41)
    {s_top : ℝ} {r : Fin m → ℝ} {mu : Fin m → Fin m → ℝ}
    (hs_top_eq : let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
      let sp := Nat.log2 e.val - 3
      let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
      let det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
      s_top = Real.sqrt ((sTopSq : ℝ) * (2 : ℝ) ^ (2 * sp) / ((2 : ℝ) ^ 32 * (e.val : ℝ) ^ 2 * det2m)))
    (hr_eq : let regs := dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN
      let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
      let B_LLL := stateToMat regs.scratch.1 m (fullStep1BInit B_act m e.val psi) sf
      let det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
      r = fun j => Real.sqrt (gsSqR B_LLL j.val / ((e.val : ℝ) ^ 2 * det2m)))
    (hmu_eq : let regs := dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN
      let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
      let B_LLL := stateToMat regs.scratch.1 m (fullStep1BInit B_act m e.val psi) sf
      mu = fun i j => (gsMuQ B_LLL i.val j.val (Nat.lt_of_lt_of_le i.isLt hM.hmk) (Nat.lt_of_lt_of_le j.isLt hM.hmk) : ℝ))
    (hs0_hi : s_top / (8 * Real.sqrt 2) ≤ Real.sqrt (1001 / 1000 : ℝ) * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32))
    (hratio_sq : ∀ j : Fin m, (531 / 100 : ℝ) ≤ (s_top / r j) ^ 2)
    (v : Fin m → ℤ)
    (hv_norm : let d := towerLevelDesc m isHeavy l
      let s_l := Real.sqrt 2 ^ l * (s_top / (8 * Real.sqrt 2))
      gsNorm r mu v ^ 2 ≤ ((18 / 20 : ℝ) * Real.sqrt (m : ℝ) * (s_l / ((2 ^ d.shift : Nat) : ℝ))) ^ 2) :
    let regs := dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN
    let sb := regs.scratch.1
    let e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
    let sp := Nat.log2 e.val - 3
    let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
    let Dfn : Nat → Nat := fun j => getU sf (dEntryAddr sb j) 14
    let dShift := dBabaiShift sTopSq Dfn m
    let M_b : Fin m → Fin m → Int := fun j r =>
      if r < j then (getS sf (muTriAddr sb j.val r.val) 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321 else 0
    let D_b : Fin m → Nat := fun j => Dfn j.val / 2 ^ dShift
    let d := towerLevelDesc m isHeavy l
    let csSq := levelCsSqModel sTopSq dShift (towerLevels isHeavy) (towerTopShift isHeavy) l d.shift
    (∑ j : Fin m, (v j).natAbs) ≤ 2 ^ 60 ∧
    ∃ pk : (initParams M_b D_b csSq).PackedVec,
      (initParams M_b D_b csSq).encode v = some pk ∧
      (initParams M_b D_b csSq).decodeFast pk = some v ∧
      (initParams M_b D_b csSq).decodeCanonical pk = some v := by
  intro regs sb e sp sTopSq Dfn dShift M_b D_b d csSq
  obtain ⟨hdetL, _, _, _, _, _, hD_eq, hmu_all, _, hD_ge512, hρ_lb, _, _, _, _⟩ := hRd
  have hm40 := hM.hm40; have hmk := hM.hmk; have hk65 := hM.hk65
  have hm65 : m ≤ 65 := by omega
  have hm1 : 1 ≤ m := by omega
  obtain ⟨hp_pos, _, _, hp_pow_lo, hp_pow_hi⟩ := prothPrime_pos_sp hpIdx
  set det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
  have hdet2m_pos : 0 < det2m := Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => gsSqR_pos hM.hB_det i) _
  have hp_posR : (0 : ℝ) < (e.val : ℝ) := by exact_mod_cast hp_pos
  have hscale_pos : 0 < (e.val : ℝ) ^ 2 * det2m := by positivity
  have hs0Lo : 2 ^ 32 ≤ s0Fp32 := le_trans (s0Light_ge_2pow32 hm40 hm65) hs0Light
  have hs0Hi33 : s0Fp32 < 2 ^ 33 := by split_ifs at hs0Hi <;> omega
  have hsTop_rel := computeSTopSqModel_rel_bounds hp_pow_lo hp_pow_hi hs0Lo hs0Hi33 hM.hdet_lo hdet2m_pos hM.hdet_lb hM.hdet_ub
  have hsTop_pos : (0 : ℝ) < (sTopSq : ℝ) := lt_of_lt_of_le (by
    have hs_pos : (0 : ℝ) < (s0Fp32 : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2 ^ 32) hs0Lo
    positivity) hsTop_rel.1
  have hsTop_posN : 0 < sTopSq := by exact_mod_cast hsTop_pos
  have hs_top_pos : 0 < s_top := by rw [hs_top_eq]; exact Real.sqrt_pos.mpr (by positivity)
  have hs_top_sq : s_top ^ 2 = (sTopSq : ℝ) * (2 : ℝ) ^ (2 * sp) / ((2 : ℝ) ^ 32 * (e.val : ℝ) ^ 2 * det2m) := by
    rw [hs_top_eq]; exact Real.sq_sqrt (by positivity)
  have hsh_eq : d.shift = if isHeavy then heavyLevelShift l else lightLevelShift l := by cases isHeavy <;> rfl
  have hexp_all : 2 * (towerTopShift isHeavy - d.shift) ≤ (towerLevels isHeavy - l) + 1 ∧
      d.shift ≤ towerTopShift isHeavy ∧
      2 * towerTopShift isHeavy + 7 = towerLevels isHeavy ∧
      1 + 2 * d.shift ≤ l ∧ l ≤ 8 + 2 * d.shift := by
    rw [hsh_eq]
    cases isHeavy
    · change l ≤ 11 at hlL
      change 2 * (2 - lightLevelShift l) ≤ (11 - l) + 1 ∧ lightLevelShift l ≤ 2 ∧
        2 * 2 + 7 = 11 ∧ 1 + 2 * lightLevelShift l ≤ l ∧ l ≤ 8 + 2 * lightLevelShift l
      interval_cases l <;> decide
    · change l ≤ 13 at hlL
      change 2 * (3 - heavyLevelShift l) ≤ (13 - l) + 1 ∧ heavyLevelShift l ≤ 3 ∧
        2 * 3 + 7 = 13 ∧ 1 + 2 * heavyLevelShift l ≤ l ∧ l ≤ 8 + 2 * heavyLevelShift l
      interval_cases l <;> decide
  have hcs_b := levelCsSqModel_bounds (sTopSq := sTopSq) (dShift := dShift)
    (Lf := towerLevels isHeavy) (topShift := towerTopShift isHeavy) (l := l) (shift_l := d.shift)
    hCsCap hexp_all.1
  -- Step A: `∑ |v_j| ≤ 2^59 < 2^60` via `backsub_abs_sum_le`
  set s0_real : ℝ := s_top / (8 * Real.sqrt 2)
  set s_l : ℝ := Real.sqrt 2 ^ l * s0_real
  have hs0_ub : s0_real ≤ 2 := by
    have hs_lt : (s0Fp32 : ℝ) / (2 : ℝ) ^ 32 ≤ 27 / 16 := by
      have h1 : s0Fp32 ≤ 27 * 2 ^ 28 := by split_ifs at hs0Hi <;> omega
      rw [div_le_iff₀ (by positivity)]
      have hR : (s0Fp32 : ℝ) ≤ 27 * (2 : ℝ) ^ 28 := by exact_mod_cast h1
      have hpow : (27 / 16 : ℝ) * (2 : ℝ) ^ 32 = 27 * (2 : ℝ) ^ 28 := by norm_num
      linarith only [hR, hpow]
    have hsq : Real.sqrt (1001 / 1000 : ℝ) ≤ 101 / 100 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h1 := mul_le_mul hsq hs_lt (by positivity) (by norm_num)
    exact hs0_hi.trans (h1.trans (by norm_num))
  have hsl_div_le : s_l / ((2 ^ d.shift : Nat) : ℝ) ≤ 32 := by
    have hpow_le : Real.sqrt 2 ^ l / ((2 ^ d.shift : Nat) : ℝ) ≤ 16 := by
      have hsq : (Real.sqrt 2 ^ l / ((2 ^ d.shift : Nat) : ℝ)) ^ 2 ≤ 16 ^ 2 := by
        rw [div_pow, ← pow_mul, mul_comm l 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, div_le_iff₀ (by positivity)]
        have h2 : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ (8 + 2 * d.shift) := pow_le_pow_right₀ (by norm_num) hexp_all.2.2.2.2
        rw [pow_add, mul_comm 2 d.shift] at h2
        have h256 : (2 : ℝ) ^ 8 = 16 ^ 2 := by norm_num
        linarith only [h2, h256]
      exact le_of_sq_le_sq hsq (by norm_num)
    have hs0_nn : 0 ≤ s0_real := by dsimp only [s0_real]; positivity
    dsimp only [s_l]; rw [mul_div_right_comm]
    exact (mul_le_mul hpow_le hs0_ub hs0_nn (by norm_num)).trans (by norm_num)
  have hgs_le : gsNorm r mu v ≤ (18 / 20 : ℝ) * Real.sqrt (m : ℝ) * (s_l / ((2 ^ d.shift : Nat) : ℝ)) :=
    le_of_sq_le_sq hv_norm (by positivity)
  have hgs_C : gsNorm r mu v ≤ 260 := by
    have hm_sq : Real.sqrt (m : ℝ) ≤ 9 := Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast (by omega : m ≤ 81)⟩
    have h1 : (18 / 20 : ℝ) * Real.sqrt (m : ℝ) * (s_l / ((2 ^ d.shift : Nat) : ℝ)) ≤ (18 / 20 : ℝ) * 9 * 32 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm_sq (by norm_num)) hsl_div_le (by positivity) (by norm_num)
    exact hgs_le.trans (h1.trans (by norm_num))
  have hsum_le59 : (∑ j : Fin m, (v j).natAbs) ≤ 2 ^ 59 := by
    have hbs := backsub_abs_sum_le hm65 (C := 260) (by norm_num)
      (fun j => by rw [hr_eq]; exact hρ_lb j.val j.isLt)
      (fun i j hji => by
        rw [hmu_eq]
        have hQ := (hmu_all i.val i.isLt j.val hji (Nat.lt_of_lt_of_le i.isLt hmk) (Nat.lt_of_lt_of_le j.isLt hmk)).1
        simpa only [Rat.cast_abs, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hQ)
      (fun j => (abs_gsCoord_le_gsNorm r mu v j).trans hgs_C)
    have hnum : 3 * (1501 / 1000 : ℝ) ^ 64 * (1240 * 260) < (2 : ℝ) ^ 59 - 1 := by
      have h1501 : (1501 / 1000 : ℝ) ^ 64 ≤ (2 : ℝ) ^ 38 := by
        have hnat : 1501 ^ 64 ≤ 2 ^ 38 * 1000 ^ 64 := by decide
        have hR : (1501 : ℝ) ^ 64 ≤ (2 : ℝ) ^ 38 * (1000 : ℝ) ^ 64 := by exact_mod_cast hnat
        rw [div_pow, div_le_iff₀ (by positivity)]; exact hR
      have hmul : 3 * (1501 / 1000 : ℝ) ^ 64 * (1240 * 260) ≤ 3 * (2 : ℝ) ^ 38 * (1240 * 260) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1501 (by norm_num)) (by norm_num)
      have h2 : 3 * (2 : ℝ) ^ 38 * (1240 * 260) < (2 : ℝ) ^ 59 - 1 := by norm_num
      exact lt_of_le_of_lt hmul h2
    have hfl : Nat.floor (3 * (1501 / 1000 : ℝ) ^ 64 * (1240 * 260)) + 1 ≤ 2 ^ 59 := by
      have hlt : Nat.floor (3 * (1501 / 1000 : ℝ) ^ 64 * (1240 * 260)) < 2 ^ 59 :=
        (Nat.floor_lt (by positivity)).mpr (by linarith only [hnum])
      omega
    exact hbs.trans hfl
  have hsum_le60 : (∑ j : Fin m, (v j).natAbs) ≤ 2 ^ 60 := hsum_le59.trans (by decide)
  -- Step B: Row error `≤ 1 / 16` for `M_b`
  have hrow_err : ∀ k0 : Fin m,
      |∑ j ∈ Finset.univ.filter (fun j : Fin m => k0 < j),
        ((M_b j k0 : ℝ) / (2 : ℝ) ^ 63 - mu j k0) * (v j : ℝ)| ≤ 1 / 16 := fun k0 => by
    have hentry : ∀ j : Fin m, k0 < j →
        |(M_b j k0 : ℝ) / (2 : ℝ) ^ 63 - mu j k0| ≤ (2 : ℝ) ^ (-64 : ℤ) + (2 : ℝ) ^ (-187 : ℤ) := fun j hkj => by
      have h1 := int_round_ediv_err (getS sf (muTriAddr sb j.val k0.val) 7) 320
      have h2 : |(M_b j k0 : ℝ) / (2 : ℝ) ^ 63 - (getS sf (muTriAddr sb j.val k0.val) 7 : ℝ) / (2 : ℝ) ^ 384| ≤
          (2 : ℝ) ^ (-64 : ℤ) := by
        have hd := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 63)
        have hrew1 : (((getS sf (muTriAddr sb j.val k0.val) 7 + (2 : ℤ) ^ 320) / (2 : ℤ) ^ (320 + 1) : ℤ) : ℝ) / (2 : ℝ) ^ 63 -
            ((getS sf (muTriAddr sb j.val k0.val) 7 : ℝ) / (2 : ℝ) ^ (320 + 1)) / (2 : ℝ) ^ 63 =
            (M_b j k0 : ℝ) / (2 : ℝ) ^ 63 - (getS sf (muTriAddr sb j.val k0.val) 7 : ℝ) / (2 : ℝ) ^ 384 := by
          dsimp only [M_b]; rw [ite_eq_left hkj, div_div, ← pow_add]
        have hrew2 : (1 / 2 : ℝ) / (2 : ℝ) ^ 63 = (2 : ℝ) ^ (-64 : ℤ) := by norm_num
        have hd' : |((((getS sf (muTriAddr sb j.val k0.val) 7 + (2 : ℤ) ^ 320) / (2 : ℤ) ^ (320 + 1) : ℤ) : ℝ) -
              (getS sf (muTriAddr sb j.val k0.val) 7 : ℝ) / (2 : ℝ) ^ (320 + 1)) / (2 : ℝ) ^ 63| ≤
            (1 / 2 : ℝ) / (2 : ℝ) ^ 63 := by
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 63)]; exact hd
        rw [sub_div, hrew1, hrew2] at hd'; exact hd'
      have h3 : |(getS sf (muTriAddr sb j.val k0.val) 7 : ℝ) / (2 : ℝ) ^ 384 - mu j k0| ≤ (2 : ℝ) ^ (-187 : ℤ) := by
        rw [hmu_eq]
        have hQ := (hmu_all j.val j.isLt k0.val hkj (Nat.lt_of_lt_of_le j.isLt hmk) (Nat.lt_of_lt_of_le k0.isLt hmk)).2
        have hR : |(getS sf (muTriAddr sb j.val k0.val) 7 : ℝ) / (2 : ℝ) ^ 384 -
            (gsMuQ (stateToMat sb m (fullStep1BInit B_act m e.val psi) sf) j.val k0.val
              (Nat.lt_of_lt_of_le j.isLt hmk) (Nat.lt_of_lt_of_le k0.isLt hmk) : ℝ)| ≤
            4 * ((8 : ℝ) ^ k0.val / (2 : ℝ) ^ 384) := by
          simpa only [one_mul, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
            Rat.cast_intCast, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hQ
        calc _ ≤ 4 * (2 : ℝ) ^ (-192 : ℤ) := hR.trans (mul_le_mul_of_nonneg_left (eight_pow_div_384_le_192 (by omega)) (by norm_num))
          _ ≤ (2 : ℝ) ^ (-187 : ℤ) := by norm_num
      have htri := abs_add_le ((M_b j k0 : ℝ) / (2 : ℝ) ^ 63 - (getS sf (muTriAddr sb j.val k0.val) 7 : ℝ) / (2 : ℝ) ^ 384)
        ((getS sf (muTriAddr sb j.val k0.val) 7 : ℝ) / (2 : ℝ) ^ 384 - mu j k0)
      rw [sub_add_sub_cancel] at htri; linarith only [htri, h2, h3]
    calc |∑ j ∈ Finset.univ.filter (fun j : Fin m => k0 < j), ((M_b j k0 : ℝ) / (2 : ℝ) ^ 63 - mu j k0) * (v j : ℝ)|
        ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => k0 < j), |((M_b j k0 : ℝ) / (2 : ℝ) ^ 63 - mu j k0) * (v j : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m => k0 < j), ((2 : ℝ) ^ (-64 : ℤ) + (2 : ℝ) ^ (-187 : ℤ)) * ((v j).natAbs : ℝ) :=
          Finset.sum_le_sum fun j hj => by
            rw [abs_mul, ← natAbs_cast_eq_abs_real]
            exact mul_le_mul_of_nonneg_right (hentry j (Finset.mem_filter.mp hj).2) (Nat.cast_nonneg _)
      _ ≤ ∑ j : Fin m, ((2 : ℝ) ^ (-64 : ℤ) + (2 : ℝ) ^ (-187 : ℤ)) * ((v j).natAbs : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ = ((2 : ℝ) ^ (-64 : ℤ) + (2 : ℝ) ^ (-187 : ℤ)) * ((∑ j : Fin m, (v j).natAbs : Nat) : ℝ) := by
          rw [← Finset.mul_sum, Nat.cast_sum]
      _ ≤ ((2 : ℝ) ^ (-64 : ℤ) + (2 : ℝ) ^ (-187 : ℤ)) * (2 : ℝ) ^ 59 :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_le59) (by positivity)
      _ ≤ 1 / 16 := by norm_num
  -- Step C: Apply `InitMath.initParams_nonoverflow_and_bound`
  let r_b : Fin m → ℝ := fun j => Real.sqrt (D_b j : ℝ)
  let c : ℝ := 19 / 20
  let s_b : ℝ := Real.sqrt (csSq : ℝ) / c
  have hDb_pos : ∀ j : Fin m, 0 < D_b j := fun j => lt_of_lt_of_le (by decide : 0 < 512) (hD_ge512 j.val j.isLt)
  have hrb_pos : ∀ j : Fin m, 0 < r_b j := fun j => Real.sqrt_pos.mpr (by exact_mod_cast hDb_pos j)
  have hsb_pos : 0 < s_b := div_pos (Real.sqrt_pos.mpr (by exact_mod_cast hcs_b.1)) (by norm_num)
  have hratio_b : ∀ j : Fin m, (D_b j : ℝ) / (csSq : ℝ) = (r_b j) ^ 2 / (c * s_b) ^ 2 := fun j => by
    have hcs_r : c * s_b = Real.sqrt (csSq : ℝ) := by dsimp only [s_b]; field_simp [(by norm_num : c ≠ 0)]
    rw [hcs_r, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  have hinit := (initParams_nonoverflow_and_bound M_b D_b csSq r_b mu
    hDb_pos hcs_b.1 (lt_trans hcs_b.2 (by decide)) hrb_pos hsb_pos (by norm_num) hratio_b).2.2.2
  set D_scale : ℝ := (e.val : ℝ) ^ 2 * det2m * (2 : ℝ) ^ 384 / ((2 : ℝ) ^ (2 * sp) * (2 : ℝ) ^ dShift)
  have hDs_pos : 0 < D_scale := by dsimp only [D_scale]; positivity
  have hrb_le : ∀ j : Fin m, (r_b j) ^ 2 ≤ (1 + (2 : ℝ) ^ (-192 : ℤ)) * D_scale * (r j) ^ 2 := fun j => by
    have h2sp : (0 : ℝ) < (2 : ℝ) ^ (2 * sp) := by positivity
    have h2384 : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
    have h2dsh : (0 : ℝ) < (2 : ℝ) ^ dShift := by positivity
    have hDj_hi : (Dfn j.val : ℝ) / (2 : ℝ) ^ 384 ≤
        (1 + (2 : ℝ) ^ (-192 : ℤ)) * (gsSqR (stateToMat sb m (fullStep1BInit B_act m e.val psi) sf) j.val / (2 : ℝ) ^ (2 * sp)) := by
      have h1 := (abs_le.mp (hD_eq j.val j.isLt).2).2
      have h8 := eight_pow_div_384_le_192 (by omega : j.val < 65)
      have hnn : 0 ≤ gsSqR (stateToMat sb m (fullStep1BInit B_act m e.val psi) sf) j.val / (2 : ℝ) ^ (2 * sp) :=
        div_nonneg (gsSqR_pos hdetL j.val).le h2sp.le
      nlinarith only [h1, mul_le_mul_of_nonneg_right h8 hnn]
    have hdb_le : (D_b j : ℝ) ≤ (Dfn j.val : ℝ) / (2 : ℝ) ^ dShift := by
      rw [le_div_iff₀ h2dsh]; exact_mod_cast Nat.div_mul_le_self (Dfn j.val) (2 ^ dShift)
    rw [Real.sq_sqrt (Nat.cast_nonneg _), hr_eq, Real.sq_sqrt (div_nonneg (gsSqR_pos hdetL j.val).le hscale_pos.le)]
    calc (D_b j : ℝ) ≤ ((Dfn j.val : ℝ) / (2 : ℝ) ^ 384) * ((2 : ℝ) ^ 384 / (2 : ℝ) ^ dShift) :=
          hdb_le.trans_eq (by field_simp [h2384.ne', h2dsh.ne'])
      _ ≤ (1 + (2 : ℝ) ^ (-192 : ℤ)) * (gsSqR (stateToMat sb m (fullStep1BInit B_act m e.val psi) sf) j.val / (2 : ℝ) ^ (2 * sp)) *
            ((2 : ℝ) ^ 384 / (2 : ℝ) ^ dShift) := mul_le_mul_of_nonneg_right hDj_hi (by positivity)
      _ = (1 + (2 : ℝ) ^ (-192 : ℤ)) * D_scale * (gsSqR (stateToMat sb m (fullStep1BInit B_act m e.val psi) sf) j.val / ((e.val : ℝ) ^ 2 * det2m)) := by
          dsimp only [D_scale]; field_simp [hp_posR.ne', hdet2m_pos.ne', h2sp.ne', h2dsh.ne', h2384.ne']
  have hraw_real_eq : ((sTopSq : ℝ) * (2 : ℝ) ^ (352 + 2 * (towerTopShift isHeavy - d.shift))) /
      (2 : ℝ) ^ (dShift + (towerLevels isHeavy - l)) = D_scale * (s_l / ((2 ^ d.shift : Nat) : ℝ)) ^ 2 := by
    have hs_l_sq : (s_l / ((2 ^ d.shift : Nat) : ℝ)) ^ 2 =
        s_top ^ 2 * ((2 : ℝ) ^ (2 * (towerTopShift isHeavy - d.shift)) / (2 : ℝ) ^ (towerLevels isHeavy - l)) := by
      dsimp only [s_l, s0_real]
      rw [div_pow, mul_pow, ← pow_mul, mul_comm l 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      have hLf_eq : towerLevels isHeavy = 2 * towerTopShift isHeavy + 7 := hexp_all.2.2.1.symm
      have hd_le : d.shift ≤ towerTopShift isHeavy := hexp_all.2.1
      have h128 : (8 : ℝ) ^ 2 * 2 = (2 : ℝ) ^ 7 := by norm_num
      rw [h128]
      have hpow_l : (2 : ℝ) ^ l * (2 : ℝ) ^ (towerLevels isHeavy - l) = (2 : ℝ) ^ (2 * towerTopShift isHeavy + 7) := by
        rw [← pow_add, Nat.add_sub_of_le hlL, hLf_eq]
      have hpow_sh : (2 : ℝ) ^ (d.shift * 2) * (2 : ℝ) ^ (2 * (towerTopShift isHeavy - d.shift)) =
          (2 : ℝ) ^ (2 * towerTopShift isHeavy) := by
        rw [← pow_add]; congr 1; omega
      field_simp [(by positivity : (2 : ℝ) ^ 7 ≠ 0), (by positivity : (2 : ℝ) ^ (d.shift * 2) ≠ 0),
        (by positivity : (2 : ℝ) ^ (towerLevels isHeavy - l) ≠ 0)]
      calc (2 : ℝ) ^ l * (2 : ℝ) ^ (towerLevels isHeavy - l)
          = (2 : ℝ) ^ (2 * towerTopShift isHeavy + 7) := hpow_l
        _ = (2 : ℝ) ^ (2 * towerTopShift isHeavy) * (2 : ℝ) ^ 7 := by rw [pow_add]
        _ = (2 : ℝ) ^ (d.shift * 2) * (2 : ℝ) ^ (2 * (towerTopShift isHeavy - d.shift)) * (2 : ℝ) ^ 7 := by rw [← hpow_sh]
        _ = (2 : ℝ) ^ 7 * (2 : ℝ) ^ (d.shift * 2) * (2 : ℝ) ^ (2 * (towerTopShift isHeavy - d.shift)) := by ring
    rw [hs_l_sq, hs_top_sq]; dsimp only [D_scale]
    rw [pow_add (2 : ℝ) 352, pow_add (2 : ℝ) dShift,
        show (2 : ℝ) ^ 384 = (2 : ℝ) ^ 352 * (2 : ℝ) ^ 32 by rw [← pow_add]]
    field_simp [(by positivity : (2 : ℝ) ^ 32 ≠ 0), (by positivity : (2 : ℝ) ^ (2 * sp) ≠ 0),
      (by positivity : (2 : ℝ) ^ dShift ≠ 0), hp_posR.ne', hdet2m_pos.ne',
      (by positivity : (2 : ℝ) ^ (towerLevels isHeavy - l) ≠ 0)]
  have hraw_ge200 : (200 : ℝ) ≤ D_scale * (s_l / ((2 ^ d.shift : Nat) : ℝ)) ^ 2 := by
    -- First prove `2^39 ≤ D_scale * s_top ^ 2` via `dBabaiMaxBit_eq_top_or_D`!
    have hDs_st_eq : D_scale * s_top ^ 2 = (sTopSq : ℝ) * (2 : ℝ) ^ 352 / (2 : ℝ) ^ dShift := by
      rw [hs_top_sq]; dsimp only [D_scale]
      rw [show (2 : ℝ) ^ 384 = (2 : ℝ) ^ 352 * (2 : ℝ) ^ 32 by rw [← pow_add]]
      field_simp [(by positivity : (2 : ℝ) ^ 32 ≠ 0), (by positivity : (2 : ℝ) ^ (2 * sp) ≠ 0),
        (by positivity : (2 : ℝ) ^ dShift ≠ 0), hp_posR.ne', hdet2m_pos.ne']
    have hDs_st_ge : (2 : ℝ) ^ 39 ≤ D_scale * s_top ^ 2 := by
      rcases dBabaiMaxBit_eq_top_or_D sTopSq Dfn m with htop | ⟨jm, hjm, hmaxD⟩
      · rw [hDs_st_eq, le_div_iff₀ (by positivity)]
        have hd_eq : dShift = Nat.log2 sTopSq + 313 := by
          dsimp only [dShift]; unfold dBabaiShift; rw [htop]; omega
        have hpow_le : (2 : Nat) ^ dShift ≤ sTopSq * 2 ^ 313 := by
          rw [hd_eq, Nat.pow_add]
          exact Nat.mul_le_mul_right _ (Nat.log2_self_le hsTop_posN.ne')
        have hR : (2 : ℝ) ^ dShift ≤ (sTopSq : ℝ) * (2 : ℝ) ^ 313 := by exact_mod_cast hpow_le
        calc (2 : ℝ) ^ 39 * (2 : ℝ) ^ dShift
            ≤ (2 : ℝ) ^ 39 * ((sTopSq : ℝ) * (2 : ℝ) ^ 313) := mul_le_mul_of_nonneg_left hR (by positivity)
          _ = (sTopSq : ℝ) * ((2 : ℝ) ^ 39 * (2 : ℝ) ^ 313) := by ring
          _ = (sTopSq : ℝ) * (2 : ℝ) ^ 352 := by rw [← pow_add]
      · have hge40 : 40 ≤ Nat.log2 (Dfn jm) := by
          have := dBabaiMaxBit_ge_top sTopSq Dfn m; rw [hmaxD] at this; omega
        have hd_add : dShift + 40 = Nat.log2 (Dfn jm) := by
          dsimp only [dShift]; unfold dBabaiShift; rw [hmaxD]; omega
        have hDb_ge : 2 ^ 40 ≤ D_b ⟨jm, hjm⟩ := by
          dsimp only [D_b]
          rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_comm 40, hd_add]
          have hposD : 0 < Dfn jm := by
            have h512 : 512 ≤ Dfn jm / 2 ^ dShift := hD_ge512 jm hjm
            by_contra h0; have hz : Dfn jm = 0 := by omega
            rw [hz, Nat.zero_div] at h512; omega
          exact Nat.log2_self_le hposD.ne'
        have hrb_ge : (2 : ℝ) ^ 40 ≤ (r_b ⟨jm, hjm⟩) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]; exact_mod_cast hDb_ge
        have h192 : (1 + (2 : ℝ) ^ (-192 : ℤ)) ≤ 2 := by norm_num
        have hDs_r : (2 : ℝ) ^ 39 ≤ D_scale * (r ⟨jm, hjm⟩) ^ 2 := by
          have hr_nn : 0 ≤ D_scale * (r ⟨jm, hjm⟩) ^ 2 := by positivity
          have h40 : (2 : ℝ) ^ 40 = 2 * (2 : ℝ) ^ 39 := by norm_num
          nlinarith only [hrb_ge, hrb_le ⟨jm, hjm⟩, h192, hr_nn, h40]
        have hr_le_st : (r ⟨jm, hjm⟩) ^ 2 ≤ s_top ^ 2 := by
          have h1 := hratio_sq ⟨jm, hjm⟩
          have hrp : 0 < r ⟨jm, hjm⟩ := by
            rw [hr_eq]; exact Real.sqrt_pos.mpr (div_pos (gsSqR_pos hdetL jm) hscale_pos)
          rw [div_pow, le_div_iff₀ (sq_pos_of_pos hrp)] at h1
          nlinarith only [h1, sq_nonneg (r ⟨jm, hjm⟩)]
        exact hDs_r.trans (mul_le_mul_of_nonneg_left hr_le_st hDs_pos.le)
    have hsl_ge : s_top ^ 2 / 64 ≤ (s_l / ((2 ^ d.shift : Nat) : ℝ)) ^ 2 := by
      dsimp only [s_l, s0_real]
      rw [div_pow, mul_pow, ← pow_mul, mul_comm l 2, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      have h1 : (2 : ℝ) ^ (1 + 2 * d.shift) ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hexp_all.2.2.2.1
      rw [pow_add, pow_one, mul_comm 2 d.shift] at h1
      rw [le_div_iff₀ (by positivity)]
      calc s_top ^ 2 / 64 * (2 : ℝ) ^ (d.shift * 2)
          = (2 * (2 : ℝ) ^ (d.shift * 2)) * (s_top ^ 2 / (8 ^ 2 * 2)) := by ring
        _ ≤ (2 : ℝ) ^ l * (s_top ^ 2 / (8 ^ 2 * 2)) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hsl_ge hDs_pos.le
    have hnum : (200 : ℝ) ≤ (2 : ℝ) ^ 39 / 64 := by norm_num
    linarith only [hmul, hDs_st_ge, hnum]
  have hcs_ge : (85 / 100 : ℝ) * (D_scale * (s_l / ((2 ^ d.shift : Nat) : ℝ)) ^ 2) ≤ (csSq : ℝ) := by
    set rawN := (sTopSq * 2 ^ (352 + 2 * (towerTopShift isHeavy - d.shift))) / 2 ^ (dShift + (towerLevels isHeavy - l))
    set rawR : ℝ := D_scale * (s_l / ((2 ^ d.shift : Nat) : ℝ)) ^ 2
    have hraw_gt : rawR - 1 < (rawN : ℝ) := by
      rw [← hraw_real_eq]
      have hlt : sTopSq * 2 ^ (352 + 2 * (towerTopShift isHeavy - d.shift)) < (rawN + 1) * 2 ^ (dShift + (towerLevels isHeavy - l)) :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (Nat.lt_succ_self rawN)
      have hR : (sTopSq : ℝ) * (2 : ℝ) ^ (352 + 2 * (towerTopShift isHeavy - d.shift)) <
          ((rawN : ℝ) + 1) * (2 : ℝ) ^ (dShift + (towerLevels isHeavy - l)) := by exact_mod_cast hlt
      have hdiv := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (dShift + (towerLevels isHeavy - l)))).mpr hR
      linarith only [hdiv]
    have hcs_gt : (361 / 400 : ℝ) * (rawN : ℝ) - 1 < (csSq : ℝ) := by
      have hle_max : (361 * rawN) / 400 ≤ csSq := le_max_right _ _
      have hlt : 361 * rawN < (csSq + 1) * 400 := by
        have h1 : 361 * rawN < ((361 * rawN) / 400 + 1) * 400 :=
          (Nat.div_lt_iff_lt_mul (by decide : 0 < 400)).mp (Nat.lt_succ_self _)
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right 400 (Nat.add_le_add_right hle_max 1))
      have hR : (361 : ℝ) * (rawN : ℝ) < ((csSq : ℝ) + 1) * 400 := by exact_mod_cast hlt
      linarith only [hR]
    linarith only [hraw_ge200, hraw_gt, hcs_gt]
  have hgs_b : gsNorm r_b mu v ≤ c * Real.sqrt (m : ℝ) * s_b := by
    have hcs_r : c * s_b = Real.sqrt (csSq : ℝ) := by dsimp only [s_b]; field_simp [(by norm_num : c ≠ 0)]
    have hrhs_sq : (c * Real.sqrt (m : ℝ) * s_b) ^ 2 = (m : ℝ) * (csSq : ℝ) := by
      calc (c * Real.sqrt (m : ℝ) * s_b) ^ 2 = (Real.sqrt (m : ℝ)) ^ 2 * (c * s_b) ^ 2 := by ring
        _ = (m : ℝ) * (csSq : ℝ) := by rw [hcs_r, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    have hsq_le : gsNorm r_b mu v ^ 2 ≤ (c * Real.sqrt (m : ℝ) * s_b) ^ 2 := by
      rw [hrhs_sq, sq_gsNorm]
      have h1 : ∑ j : Fin m, (gsCoord r_b mu v j) ^ 2 ≤
          (1 + (2 : ℝ) ^ (-192 : ℤ)) * D_scale * gsNorm r mu v ^ 2 := by
        rw [sq_gsNorm, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        unfold gsCoord; rw [mul_pow, mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hrb_le j) (sq_nonneg _)
      have h2 : (1 + (2 : ℝ) ^ (-192 : ℤ)) * ((18 / 20 : ℝ) ^ 2) ≤ 85 / 100 := by
        linarith only [two_pow_neg192_le_1e6]
      have h3 : (1 + (2 : ℝ) ^ (-192 : ℤ)) * D_scale * gsNorm r mu v ^ 2 ≤
          (85 / 100 : ℝ) * (m : ℝ) * (D_scale * (s_l / ((2 ^ d.shift : Nat) : ℝ)) ^ 2) := by
        have hvn' : gsNorm r mu v ^ 2 ≤ (18 / 20 : ℝ) ^ 2 * (m : ℝ) * (s_l / ((2 ^ d.shift : Nat) : ℝ)) ^ 2 := by
          have hrew : ((18 / 20 : ℝ) * Real.sqrt (m : ℝ) * (s_l / ((2 ^ d.shift : Nat) : ℝ))) ^ 2 =
              (18 / 20 : ℝ) ^ 2 * (m : ℝ) * (s_l / ((2 ^ d.shift : Nat) : ℝ)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          dsimp only [d, s_l] at hv_norm
          rwa [hrew] at hv_norm
        calc (1 + (2 : ℝ) ^ (-192 : ℤ)) * D_scale * gsNorm r mu v ^ 2
            ≤ (1 + (2 : ℝ) ^ (-192 : ℤ)) * D_scale * ((18 / 20 : ℝ) ^ 2 * (m : ℝ) * (s_l / ((2 ^ d.shift : Nat) : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_left hvn' (by positivity)
          _ = ((1 + (2 : ℝ) ^ (-192 : ℤ)) * (18 / 20 : ℝ) ^ 2) * (m : ℝ) * (D_scale * (s_l / ((2 ^ d.shift : Nat) : ℝ)) ^ 2) := by ring
          _ ≤ (85 / 100 : ℝ) * (m : ℝ) * (D_scale * (s_l / ((2 ^ d.shift : Nat) : ℝ)) ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)) (by positivity)
      have h4 : (85 / 100 : ℝ) * (m : ℝ) * (D_scale * (s_l / ((2 ^ d.shift : Nat) : ℝ)) ^ 2) ≤ (m : ℝ) * (csSq : ℝ) := by
        have := mul_le_mul_of_nonneg_left hcs_ge (Nat.cast_nonneg m); linarith only [this]
      exact h1.trans (h3.trans h4)
    exact le_of_sq_le_sq hsq_le (by positivity)
  exact ⟨hsum_le60, hinit v hgs_b hrow_err⟩

-- =====================================================================
-- Section 2: Short-Vector Completeness (`step1Ready_short_complete`)
-- =====================================================================

/-- Proves `isShort w = true` completeness in `.ready` via `FPTSq65.certifiedTSq_ge`. -/
theorem step1Ready_short_complete {k m pv detSqFp32 : Nat}
    {psi : List Nat} {basis : Basis k}
    {B_act B_init B_LLL : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {η_s0 : ℝ}
    {U : Matrix (Fin m) (Fin m) ℤ} {PSI : Nat → Nat}
    (hpv : 0 < pv)
    (hM : Step0MathData k m detSqFp32 basis B_act D_s0 η_s0)
    (hD_lo : ∀ i < m, (1 - η_s0) * gsSqR B_act i ≤ (D_s0 i : ℝ) / (2 : ℝ) ^ 384)
    (hB_sup_pref : ∀ r (hr : r < m - 1), ∀ c : Fin k,
      B_init ⟨r, by have := hM.hmk; omega⟩ c = (pv : ℤ) * B_act ⟨r, by have := hM.hmk; omega⟩ c)
    (hB_sup_last : ∀ c : Fin k,
      B_init ⟨m - 1, by have := hM.hm40; have := hM.hmk; omega⟩ c =
        B_act ⟨m - 1, by have := hM.hm40; have := hM.hmk; omega⟩ c +
          ∑ j : Fin (m - 1), ((psi.getD j.val 0 : Nat) : ℤ) * B_act ⟨j.val, by have := hM.hmk; omega⟩ c)
    (hUB : ∀ r : Fin m, ∀ c : Fin k,
      B_LLL ⟨r.val, Nat.lt_of_lt_of_le r.isLt hM.hmk⟩ c =
        ∑ u : Fin m, U r u * B_init ⟨u.val, Nat.lt_of_lt_of_le u.isLt hM.hmk⟩ c)
    (hUpsi : ∀ r : Fin m, ((PSI r.val : ℤ) - U r ⟨m - 1, by have := hM.hm40; omega⟩) % (pv : ℤ) = 0)
    (w z : Fin m → ℤ) (hz : z ≠ 0)
    (hEq : (((1 : ℝ) / (pv : ℝ)) • (normGS B_act hM.hmk * ((superBasisMat m pv psi * Uᵀ).map Int.cast))).mulVec (liftZ w) =
      (normGS B_act hM.hmk).mulVec (liftZ z))
    (hShort : vecSqNorm ((normGS B_act hM.hmk).mulVec (liftZ z)) ≤
      (9999999 / 10000000 : ℝ) * ((2951135 : ℝ) / 1000000) ^ 2) :
    step3IsShortPure k m pv (certifiedTSq m 384 D_s0) PSI B_LLL w = true := by
  have hm1 : 1 ≤ m := by have := hM.hm40; omega
  have hmk := hM.hmk
  have hp_posR : (0 : ℝ) < (pv : ℝ) := by exact_mod_cast hpv
  have hnorm_unit : IsUnit (normGS B_act hmk) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [normGS_det_eq_one hm1 hmk hM.hB_det]; exact isUnit_one)
  obtain ⟨Q, hQ⟩ := hnorm_unit.exists_left_inv
  have hmulR : ((1 : ℝ) / (pv : ℝ)) • (((superBasisMat m pv psi * Uᵀ).map Int.cast).mulVec (liftZ w)) = liftZ z := by
    have h1 : (normGS B_act hmk).mulVec (((1 : ℝ) / (pv : ℝ)) • (((superBasisMat m pv psi * Uᵀ).map Int.cast).mulVec (liftZ w))) =
        (normGS B_act hmk).mulVec (liftZ z) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec]; exact hEq
    have h2 := congrArg Q.mulVec h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, Matrix.one_mulVec] at h2
    exact h2
  have hmulZ : (superBasisMat m pv psi * Uᵀ).mulVec w = (pv : ℤ) • z := funext fun j => by
    have hj := congrFun hmulR j
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, liftZ] at hj ⊢
    have hmul' : (∑ i : Fin m, ((superBasisMat m pv psi * Uᵀ) j i : ℝ) * (w i : ℝ)) = (pv : ℝ) * (z j : ℝ) := by
      field_simp [hp_posR.ne'] at hj; linarith only [hj]
    have hcast : (((∑ i : Fin m, (superBasisMat m pv psi * Uᵀ) j i * w i : ℤ) : ℝ)) = (((pv : ℤ) * z j : ℤ) : ℝ) := by
      push_cast; exact hmul'
    exact_mod_cast hcast
  -- 1. `∃ j, w j ≠ 0`
  have hw_nz : ∃ j : Fin m, w j ≠ 0 := by
    by_contra hall; push_neg at hall
    have hw0 : w = 0 := funext hall
    rw [hw0, Matrix.mulVec_zero] at hmulZ
    apply hz; funext j
    have := congrFun hmulZ j
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (Int.natCast_ne_zero.mpr hpv.ne')
  -- 2. `(pv : ℤ) ∣ ∑ j, PSI j * w j`
  have hdvd_psi : (pv : ℤ) ∣ ∑ j : Fin m, (PSI j.val : ℤ) * w j := by
    have hlast := congrFun hmulZ ⟨m - 1, by omega⟩
    rw [← Matrix.mulVec_mulVec, superBasisMat_mulVec_apply hm1] at hlast
    have hnot : ¬((⟨m - 1, by omega⟩ : Fin m).val + 1 < m) := by dsimp only; omega
    rw [ite_eq_right hnot] at hlast
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul] at hlast
    have hdvd_U : (pv : ℤ) ∣ ∑ j : Fin m, U j ⟨m - 1, by omega⟩ * w j := ⟨z ⟨m - 1, by omega⟩, hlast⟩
    have hdvd_diff : (pv : ℤ) ∣ ∑ j : Fin m, ((PSI j.val : ℤ) - U j ⟨m - 1, by omega⟩) * w j :=
      Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero (hUpsi j)) _
    have hsum_eq : ∑ j : Fin m, (PSI j.val : ℤ) * w j =
        (∑ j : Fin m, ((PSI j.val : ℤ) - U j ⟨m - 1, by omega⟩) * w j) +
        (∑ j : Fin m, U j ⟨m - 1, by omega⟩ * w j) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_eq]; exact dvd_add hdvd_diff hdvd_U
  -- 3. `vZ c := ∑ r, z r * B_act r c`, norm bound via `certifiedTSq_ge`
  let vZ : Fin k → ℤ := fun c => ∑ r : Fin m, z r * B_act ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmk⟩ c
  have hmul_vZ : ∀ c : Fin k, (pv : ℤ) * vZ c = ∑ j : Fin m, B_LLL ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c * w j := fun c => by
    have hinit_mat : ∀ u : Fin m,
        B_init ⟨u.val, Nat.lt_of_lt_of_le u.isLt hmk⟩ c =
          ∑ r : Fin m, superBasisMat m pv psi r u * B_act ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmk⟩ c := fun u => by
      by_cases hu : u.val + 1 < m
      · rw [hB_sup_pref u.val (by omega) c, Finset.sum_eq_single u]
        · dsimp only [superBasisMat]; rw [ite_eq_left hu, ite_eq_left rfl]
        · intro r _ hne; dsimp only [superBasisMat]; rw [ite_eq_left hu, ite_eq_right hne, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hueq : u.val = m - 1 := by have := u.isLt; omega
        have huf : u = ⟨m - 1, by omega⟩ := Fin.ext hueq
        rw [huf, hB_sup_last c, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m - 1, by omega⟩ : Fin m))]
        have hlast_t : superBasisMat m pv psi ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ = 1 := by
          dsimp only [superBasisMat]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [hlast_t, one_mul]; congr 1
        refine Finset.sum_bij (fun j _ => (⟨j.val, by omega⟩ : Fin m))
          (fun j _ => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin m => x.val) h))
          (fun j hj => ⟨⟨j.val, by have := (Finset.mem_erase.mp hj).1; have := j.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun j _ => by dsimp only [superBasisMat]; rw [ite_eq_right (by omega), ite_eq_left (by omega)])
    calc (pv : ℤ) * vZ c
        = ∑ r : Fin m, ((pv : ℤ) * z r) * B_act ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmk⟩ c := by
          dsimp only [vZ]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ r : Fin m, ((superBasisMat m pv psi * Uᵀ).mulVec w r) * B_act ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmk⟩ c :=
          Finset.sum_congr rfl fun r _ => by rw [hmulZ]; rfl
      _ = ∑ r : Fin m, (∑ j : Fin m, (∑ u : Fin m, superBasisMat m pv psi r u * U j u) * w j) *
            B_act ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmk⟩ c :=
          Finset.sum_congr rfl fun r _ => by simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ j : Fin m, (∑ u : Fin m, U j u *
            (∑ r : Fin m, superBasisMat m pv psi r u * B_act ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmk⟩ c)) * w j := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ j : Fin m, B_LLL ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmk⟩ c * w j :=
          Finset.sum_congr rfl fun j _ => by rw [hUB j c]; congr 1; exact Finset.sum_congr rfl fun u _ => by rw [hinit_mat u]
  set det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
  have hdet2m_pos : 0 < det2m := Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => gsSqR_pos hM.hB_det i) _
  have hvZ_sq_le : (∑ c : Fin k, (vZ c).natAbs ^ 2) ≤ certifiedTSq m 384 D_s0 := by
    have hnorm_eq : ((∑ c : Fin k, (vZ c).natAbs ^ 2 : Nat) : ℝ) = det2m * vecSqNorm ((normGS B_act hmk).mulVec (liftZ z)) := by
      have hng := vecSqNorm_normGS_mulVec hM.hB_det hmk z
      change vecSqNorm ((normGS B_act hmk).mulVec (liftZ z)) = _ / det2m at hng
      rw [hng, mul_div_cancel₀ _ hdet2m_pos.ne', Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hcast : (∑ r : Fin m, (z r : ℝ) * (B_act ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmk⟩ c : ℝ)) = (vZ c : ℝ) := by
        dsimp only [vZ]; push_cast; rfl
      rw [hcast, Nat.cast_pow, natAbs_cast_eq_abs_real, sq_abs]
    have hT_ge := (certifiedTSq_ge hm1 hM.hη_0 hM.hη_1 (fun i _ => gsSqR_pos hM.hB_det i)
      (prod_gsSqR_ge_one hM.hB_det hmk) hM.hD_pos hD_lo).2
    have hgamma_eq : ((Submission.Step0.GAMMA_NUM : ℝ) / (Submission.Step0.GAMMA_DEN : ℝ)) = (2951135 : ℝ) / 1000000 := by
      unfold Submission.Step0.GAMMA_NUM Submission.Step0.GAMMA_DEN; rfl
    rw [hgamma_eq] at hT_ge
    have hlt_R : ((∑ c : Fin k, (vZ c).natAbs ^ 2 : Nat) : ℝ) < ((certifiedTSq m 384 D_s0 + 1 : Nat) : ℝ) := by
      rw [hnorm_eq]; push_cast
      have h1 := mul_le_mul_of_nonneg_left hShort hdet2m_pos.le
      linarith only [h1, hT_ge]
    have hlt_N : (∑ c : Fin k, (vZ c).natAbs ^ 2) < certifiedTSq m 384 D_s0 + 1 := by exact_mod_cast hlt_R
    omega
  -- 4. Construct `v : Fin k → BitVec 64` with `(v c).toInt = vZ c` and `∃ c, v c ≠ 0#64`
  have hvZ_abs_lt : ∀ c : Fin k, (vZ c).natAbs < 2 ^ 60 := fun c => by
    have h1 : (vZ c).natAbs ^ 2 ≤ ∑ c' : Fin k, (vZ c').natAbs ^ 2 :=
      Finset.single_le_sum (f := fun c' : Fin k => (vZ c').natAbs ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
    have hlt : (vZ c).natAbs ^ 2 < (2 ^ 60) ^ 2 := lt_of_le_of_lt (h1.trans hvZ_sq_le) (lt_of_lt_of_le hM.hT_lt (by decide))
    nlinarith
  let v : Fin k → BitVec 64 := fun c => BitVec.ofInt 64 (vZ c)
  have hv_toInt : ∀ c : Fin k, (v c).toInt = vZ c := fun c => by
    have habs := hvZ_abs_lt c
    dsimp only [v]; rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have hv_nz : ∃ c : Fin k, v c ≠ 0#64 := by
    have hsq_pos : 0 < vecSqNorm ((normGS B_act hmk).mulVec (liftZ z)) := by
      by_contra hle; push_neg at hle
      have hzero : (normGS B_act hmk).mulVec (liftZ z) = 0 := funext fun i => by
        have h1 : ((normGS B_act hmk).mulVec (liftZ z) i) ^ 2 ≤ vecSqNorm ((normGS B_act hmk).mulVec (liftZ z)) :=
          Finset.single_le_sum (f := fun i' : Fin m => ((normGS B_act hmk).mulVec (liftZ z) i') ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp (le_antisymm (h1.trans hle) (sq_nonneg _))
      have h2 := congrArg Q.mulVec hzero
      rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
      exact hz (funext fun i => Int.cast_eq_zero.mp (congrFun h2 i))
    have hsum_pos : 0 < ∑ c : Fin k, (vZ c).natAbs ^ 2 := by
      have hnorm_eq : ((∑ c : Fin k, (vZ c).natAbs ^ 2 : Nat) : ℝ) = det2m * vecSqNorm ((normGS B_act hmk).mulVec (liftZ z)) := by
        have hng := vecSqNorm_normGS_mulVec hM.hB_det hmk z
        change vecSqNorm ((normGS B_act hmk).mulVec (liftZ z)) = _ / det2m at hng
        rw [hng, mul_div_cancel₀ _ hdet2m_pos.ne', Nat.cast_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hcast : (∑ r : Fin m, (z r : ℝ) * (B_act ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmk⟩ c : ℝ)) = (vZ c : ℝ) := by
          dsimp only [vZ]; push_cast; rfl
        rw [hcast, Nat.cast_pow, natAbs_cast_eq_abs_real, sq_abs]
      have hR : (0 : ℝ) < ((∑ c : Fin k, (vZ c).natAbs ^ 2 : Nat) : ℝ) := by
        rw [hnorm_eq]; exact mul_pos hdet2m_pos hsq_pos
      exact_mod_cast hR
    by_contra hall; push_neg at hall
    have h0 : ∑ c : Fin k, (vZ c).natAbs ^ 2 = 0 := Finset.sum_eq_zero fun c _ => by
      have hc : vZ c = 0 := by rw [← hv_toInt c, hall c]; rfl
      rw [hc]; rfl
    omega
  unfold step3IsShortPure
  classical
  refine decide_eq_true ⟨v, hw_nz, hdvd_psi, fun i => ?_, hv_nz, ?_⟩
  · rw [hv_toInt i, hmul_vZ i]
    refine Finset.sum_congr rfl fun j _ => by rw [dite_eq_left (Nat.lt_of_lt_of_le j.isLt hmk)]
  · simpa only [hv_toInt] using hvZ_sq_le

-- =====================================================================
-- Section 3: Master `fullStep1_outcome_valid` Theorem
-- =====================================================================

/-- **Master Pure-Math Step 1 Validity Theorem (`fullStep1_outcome_valid`):**
Proves `FullProgramProbPrime.Step1OutcomeValid` for `fullStep1Outcome` across ALL valid
`(isHeavy, pIdx, s0Fp32, psi)` given `Step0MathData` and `hD_lo`. -/
theorem fullStep1_outcome_valid {p k m detSqFp32 pIdx s0Fp32 : Nat} {isHeavy : Bool}
    {psi : List Nat} {basis : Basis k}
    {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {η_s0 : ℝ}
    (hkp : k ≤ p) (hp65 : p ≤ 65)
    (hpIdx : pIdx < 144) (hpMode : isHeavy = false → pIdx < 18)
    (hM : Step0MathData k m detSqFp32 basis B_act D_s0 η_s0)
    (hD_lo : ∀ i < m, (1 - η_s0) * gsSqR B_act i ≤ (D_s0 i : ℝ) / (2 : ℝ) ^ 384)
    (hs0Light : (dimParams m).s0LightFp32 ≤ s0Fp32)
    (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hpsiLen : psi.length = m)
    (hpsiLt : ∀ x ∈ psi, x < (prothPrimeTable.getD pIdx ⟨1, 6, 3⟩).val) :
    Step1OutcomeValid (detSqFp32 := detSqFp32) hM.hmk B_act isHeavy pIdx s0Fp32 psi
      (fullStep1Outcome B_act D_s0 detSqFp32 m isHeavy pIdx s0Fp32 psi) := by
  have hm40 := hM.hm40; have hmk := hM.hmk; have hk1 := hM.hk1; have hk65 := hM.hk65
  have hk0 : 0 < k := hk1
  have hm65 : m ≤ 65 := by omega
  have hm1 : 1 ≤ m := by omega
  have hs0Lo : 2 ^ 32 ≤ s0Fp32 := le_trans (s0Light_ge_2pow32 hm40 hm65) hs0Light
  obtain ⟨sf, hres⟩ := fullStep1_det_of_mathData hkp hp65 hpIdx hpMode hM hs0Lo hs0Hi hpsiLen hpsiLt
  set regs := dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN
  set sb := regs.scratch.1
  set e := prothPrimeTable.getD pIdx ⟨1, 6, 3⟩
  set sp := Nat.log2 e.val - 3
  set sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
  set B_init := fullStep1BInit B_act m e.val psi
  set Tsq := certifiedTSq m 384 D_s0
  obtain ⟨hp_pos, _, _, _, _⟩ := prothPrime_pos_sp hpIdx
  obtain ⟨hB_init_det, hB_sup_pref, hB_sup_last, _⟩ := fullStep1BInit_spec hM.hB_det hm1 hmk hp_pos psi
  change (Matrix.of B_init).det ≠ 0 at hB_init_det
  change ∀ r (hr : r < m - 1), ∀ c : Fin k, B_init ⟨r, by omega⟩ c = (e.val : ℤ) * B_act ⟨r, by omega⟩ c at hB_sup_pref
  change ∀ c : Fin k, B_init ⟨m - 1, by omega⟩ c =
    B_act ⟨m - 1, by omega⟩ c + ∑ j : Fin (m - 1), ((psi.getD j.val 0 : Nat) : ℤ) * B_act ⟨j.val, by omega⟩ c at hB_sup_last
  have hB0_match : ∀ {st_f : LLLPureState k}, LLLMatchesPure sb m 1 B_init m st_f sf →
      (∑ c ∈ Finset.range k,
        (((if hk' : 0 < k then if hc : c < k then st_f.B ⟨0, hk'⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int)) *
         ((if hk' : 0 < k then if hc : c < k then st_f.B ⟨0, hk'⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int))).toNat) =
      (∑ c ∈ Finset.range k, ((getS sf (bEntryAddr sb k 0 c) 4 / (e.val : Int)) *
        (getS sf (bEntryAddr sb k 0 c) 4 / (e.val : Int))).toNat) := fun {st_f} hmp =>
    Finset.sum_congr rfl fun c hc => by
      have hck := Finset.mem_range.mp hc
      rw [dite_eq_left hk0, dite_eq_left hck]
      have h0 := congrFun (congrFun hmp.1 ⟨0, hk0⟩) ⟨c, hck⟩
      dsimp only [stateToMat] at h0; rw [ite_eq_left (by omega : 0 < m)] at h0; rw [h0]
  rcases hres with ⟨_, hpsi0_2, hsq2, n2, st2, hrun2, hmp2⟩ |
      ⟨_, hAb⟩ |
      ⟨_, hdsh_lt, hcs_lt, hDb_bd, hMb_bd, hSl_bd, hRd⟩
  · -- Outcome 2: `.hit`
    rw [fullStep1Outcome_of_run hpsiLen hpsiLt hrun2]
    have hcond : st2.PSI 0 = 0 ∧
        (∑ c ∈ Finset.range k,
          (((if hk' : 0 < k then if hc : c < k then st2.B ⟨0, hk'⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int)) *
           ((if hk' : 0 < k then if hc : c < k then st2.B ⟨0, hk'⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int))).toNat) ≤ Tsq :=
      ⟨(hmp2.2.1 (by decide) 0 hm1).symm.trans hpsi0_2, by rw [hB0_match hmp2]; exact hsq2⟩
    rw [ite_eq_right (by decide : ¬(false = true)), ite_eq_left hcond]
    trivial
  · -- Outcome 1: `.abort`
    have hab_eq : fullStep1Outcome B_act D_s0 detSqFp32 m isHeavy pIdx s0Fp32 psi = .abort := by
      rcases hAb with ⟨_, _, _, _, _, n1, st1, hrun1, _⟩ |
          ⟨_, _, _, _, hD0_nat, _, hD0_le, hnohit1, n1, st1, hrun1, hmp1⟩
      · rw [fullStep1Outcome_of_run hpsiLen hpsiLt hrun1, ite_eq_left rfl]
      · rw [fullStep1Outcome_of_run hpsiLen hpsiLt hrun1, ite_eq_right (by decide : ¬(false = true))]
        have hnot_hit : ¬(st1.PSI 0 = 0 ∧
            (∑ c ∈ Finset.range k,
              (((if hk' : 0 < k then if hc : c < k then st1.B ⟨0, hk'⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int)) *
               ((if hk' : 0 < k then if hc : c < k then st1.B ⟨0, hk'⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int))).toNat) ≤ Tsq) := by
          rintro ⟨hpz, hle⟩
          rw [hB0_match hmp1] at hle
          have hpz' : getU sf (psiEntryAddr sb 0) 4 = 0 := (hmp1.2.1 (by decide) 0 hm1).trans hpz
          rcases hnohit1 with hnz | hgt
          · exact hnz hpz'
          · exact Nat.not_le_of_gt hgt hle
        have hD0_eq : (st1.D 0).toNat = getU sf (dEntryAddr sb 0) 14 := by
          rw [hD0_nat, ← hmp1.2.2.2 0 hm1]
        rw [ite_eq_right hnot_hit, ite_eq_left (hD0_eq.symm ▸ hD0_le)]
    rw [hab_eq]
    exact step1Abort_valid (p := p) hpIdx hM hD_lo hAb
  · -- Outcome 0: `.ready`
    have ⟨hdetL, hS, hfix, hpsiInv, hpass0, _, hD_eq, _, _, _, _, _, _, hnohit0, n0, st0', hrun0, hmp0⟩ := hRd
    have hDfn_eq : ∀ j < m, (st0'.D j).toNat = getU sf (dEntryAddr sb j) 14 := fun j hj => by
      have hD0 := (hD_eq j hj).1; dsimp only at hD0
      rw [hD0, ← hmp0.2.2.2 j hj]
    have hnot_hit : ¬(st0'.PSI 0 = 0 ∧
        (∑ c ∈ Finset.range k,
          (((if hk' : 0 < k then if hc : c < k then st0'.B ⟨0, hk'⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int)) *
           ((if hk' : 0 < k then if hc : c < k then st0'.B ⟨0, hk'⟩ ⟨c, hc⟩ else 0 else 0) / (e.val : Int))).toNat) ≤ Tsq) := by
      rintro ⟨hpz, hle⟩
      rw [hB0_match hmp0] at hle
      have hpz' : getU sf (psiEntryAddr sb 0) 4 = 0 := (hmp0.2.1 (by decide) 0 hm1).trans hpz
      rcases hnohit0 with hnz | hgt
      · exact hnz hpz'
      · exact Nat.not_le_of_gt hgt hle
    have hnot_ab : ¬((st0'.D 0).toNat ≤ ((e.val * e.val * (detSqFp32 + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38)) := by
      rw [hDfn_eq 0 hm1]; exact Nat.not_le_of_gt hpass0
    rw [fullStep1Outcome_of_run hpsiLen hpsiLt hrun0, ite_eq_right (by decide : ¬(false = true)),
        ite_eq_right hnot_hit, ite_eq_right hnot_ab]
    have hdsh_eq : dBabaiShift sTopSq (fun j => (st0'.D j).toNat) m =
        dBabaiShift sTopSq (fun j => getU sf (dEntryAddr sb j) 14) m :=
      dBabaiShift_congr hDfn_eq
    have hMb_eq : (fun j r : Fin m => if r < j then (st0'.MU j.val r.val + (2 : Int) ^ 320) / (2 : Int) ^ 321 else 0) =
        (fun j r : Fin m => if r < j then (getS sf (muTriAddr sb j.val r.val) 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321 else 0) := by
      funext j r; split_ifs with hrj
      · rw [← hmp0.2.2.1 j.val j.isLt r.val hrj]
      · rfl
    have hDb_eq : (fun j : Fin m => (st0'.D j.val).toNat / 2 ^ dBabaiShift sTopSq (fun j => (st0'.D j).toNat) m) =
        (fun j : Fin m => getU sf (dEntryAddr sb j.val) 14 / 2 ^ dBabaiShift sTopSq (fun j => getU sf (dEntryAddr sb j) 14) m) := by
      funext j; rw [hdsh_eq, hDfn_eq j.val j.isLt]
    obtain ⟨U, hUdet, hUB, hUpsi⟩ := psiInv_exists_unimodular hdetL hB_init_det hS hfix hpsiInv
    obtain ⟨hKlein0, hs_top_eq, hr_eq, hmu_eq, hs0_bd, hratio_sq⟩ :=
      step1Ready_klein_valid (p := p) hpIdx hM hs0Light hs0Hi hRd
    let hKlein : KleinNDParamValid m
        (fun i j => (-(st0'.MU i j) + (2 : Int) ^ 257) / (2 : Int) ^ 258)
        (fun j => step1KleinParam (st0'.D j).toNat sTopSq) :=
      { hd65 := hKlein0.hd65, s_top := hKlein0.s_top, hs_pos := hKlein0.hs_pos
        r := hKlein0.r, hr_pos := hKlein0.hr_pos, mu := hKlein0.mu, hmu := hKlein0.hmu
        hM := fun i j hji => by rw [← hmp0.2.2.1 i.val i.isLt j.val hji]; exact hKlein0.hM i j hji
        σ_eff := hKlein0.σ_eff, hσx_ge := hKlein0.hσx_ge, hσe_ge := hKlein0.hσe_ge, hσrel := hKlein0.hσrel
        hinv := fun j => by rw [hDfn_eq j.val j.isLt]; exact hKlein0.hinv j
        hα_lo := fun j => by rw [hDfn_eq j.val j.isLt]; exact hKlein0.hα_lo j
        hα_hi := fun j => by rw [hDfn_eq j.val j.isLt]; exact hKlein0.hα_hi j
        hcMax_lo := fun j => by rw [hDfn_eq j.val j.isLt]; exact hKlein0.hcMax_lo j
        hcMax_hi := fun j => by rw [hDfn_eq j.val j.isLt]; exact hKlein0.hcMax_hi j }
    have hUpsi_st : ∀ r : Fin m, ((st0'.PSI r.val : ℤ) - U r ⟨m - 1, by omega⟩) % (e.val : ℤ) = 0 := fun r => by
      have h1 := (hUpsi r).2
      have hsum : ∑ u : Fin m, U r u * ((if u.val = m - 1 then 1 else 0 : Nat) : ℤ) = U r ⟨m - 1, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
        · rw [ite_eq_left rfl]; push_cast; ring
        · intro u _ hne; rw [ite_eq_right (fun h => hne (Fin.ext h))]; push_cast; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum, hmp0.2.1 (by decide) r.val r.isLt] at h1; exact h1
    have hUB_st : ∀ r : Fin m, ∀ c : Fin k,
        st0'.B ⟨r.val, Nat.lt_of_lt_of_le r.isLt hmk⟩ c =
          ∑ u : Fin m, U r u * B_init ⟨u.val, Nat.lt_of_lt_of_le u.isLt hmk⟩ c := fun r c => by
      rw [← hmp0.1]; exact hUB r c
    unfold Step1OutcomeValid; dsimp only
    refine ⟨fun j hj => ⟨hKlein.σ_eff ⟨j, hj⟩, hKlein.hσe_ge ⟨j, hj⟩, hKlein.hinv ⟨j, hj⟩,
        hKlein.hα_lo ⟨j, hj⟩, hKlein.hα_hi ⟨j, hj⟩, hKlein.hcMax_lo ⟨j, hj⟩, hKlein.hcMax_hi ⟨j, hj⟩⟩,
      by rw [hdsh_eq]; exact hdsh_lt,
      by rw [hdsh_eq]; exact hcs_lt,
      fun j => by
        change 0 < (fun t : Fin m => (st0'.D t.val).toNat / 2 ^ dBabaiShift sTopSq (fun j => (st0'.D j).toNat) m) j ∧
          (fun t : Fin m => (st0'.D t.val).toNat / 2 ^ dBabaiShift sTopSq (fun j => (st0'.D j).toNat) m) j < 2 ^ 42
        rw [hDb_eq]; exact hDb_bd j,
      fun r j hrj => by
        change -(2 ^ 63 : Int) ≤ (fun a b : Fin m => if b < a then (st0'.MU a.val b.val + (2 : Int) ^ 320) / (2 : Int) ^ 321 else 0) j r ∧
          (fun a b : Fin m => if b < a then (st0'.MU a.val b.val + (2 : Int) ^ 320) / (2 : Int) ^ 321 else 0) j r < 2 ^ 63
        rw [hMb_eq]; exact hMb_bd r j hrj,
      fun l hl1 hlL => by rw [hDb_eq, hdsh_eq, hMb_eq]; exact hSl_bd l hl1 hlL,
      U, hKlein, hUdet, ?_, hs0_bd, ?_, ?_⟩
    · intro w
      change gsNorm hKlein0.r hKlein0.mu w ^ 2 = _
      rw [hr_eq, hmu_eq]
      exact gsNorm_sq_eq_vecSqNorm_Bsup hm1 hmk hp_pos hM.hB_det hdetL hB_sup_pref hB_sup_last hUB w
    · intro l hl1 hlL v hv_norm
      have hv_gs : gsNorm hKlein0.r hKlein0.mu v ^ 2 ≤
          ((18 / 20 : ℝ) * Real.sqrt (m : ℝ) * (Real.sqrt 2 ^ l * (hKlein0.s_top / (8 * Real.sqrt 2)) /
            ((2 ^ (towerLevelDesc m isHeavy l).shift : Nat) : ℝ))) ^ 2 := by
        rwa [hr_eq, hmu_eq, gsNorm_sq_eq_vecSqNorm_Bsup hm1 hmk hp_pos hM.hB_det hdetL hB_sup_pref hB_sup_last hUB v]
      rw [hDb_eq, hdsh_eq, hMb_eq]
      exact step1Ready_babai_valid (p := p) hpIdx hM hs0Light hs0Hi hl1 hlL hRd hcs_lt
        hs_top_eq hr_eq hmu_eq hs0_bd.2 hratio_sq v hv_gs
    · intro w z hz hEq hShort
      exact step1Ready_short_complete hp_pos hM hD_lo hB_sup_pref hB_sup_last hUB_st hUpsi_st w z hz hEq hShort

end Submission.Tower
