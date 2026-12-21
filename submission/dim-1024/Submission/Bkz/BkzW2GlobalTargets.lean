import Submission.Bkz.BkzW2GlobalCoroutine

/-!
# Wave-2B Milestone-2 Certified Target Library (`dim-128..1024`, 13 Tracks)

Certifies ALL 13 high-dimensional Hermite-SVP Pareto records on `ref-dim-1024-99` using the
2-stage progressive Balanced-LLL `BKZ-40 → BKZ-63/64` RV64IM coroutine (`bkzImage cfg`) and
odd+even Cohn–Elkies sphere-packing bounds (`d = 2..64`), EVERY track strictly `< 2^256` cycles!
Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.W2GlobalTargets

open scoped BigOperators
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate HermiteSVP.Lll
open HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution
open HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.W2Global
open HermiteSVP.Bkz.W2GlobalBlocks HermiteSVP.Bkz.W2GlobalCoroutine

/-! ## Section 1: Pure-`Nat` Computable Upper Bound for `w2gTotalCyclesCap` -/

def w2gCoreHi : Nat := 805782724422417952356658250755

def sumRangeNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRangeNat f n + f n

theorem sum_range_eq_sumRangeNat (f : Nat → Nat) :
    ∀ n, (∑ i ∈ Finset.range n, f i) = sumRangeNat f n
  | 0 => by simp [sumRangeNat]
  | n + 1 => by rw [Finset.sum_range_succ, sum_range_eq_sumRangeNat f n]; rfl

def stageAStepUpper (cfg : BkzConfig) (maxDim node1 pos : Nat) : Nat :=
  enumCyclesBoundOf cfg (hlLimbsAt maxDim (min (pos + 40) maxDim)) node1 +
    insertCyclesCap cfg + w2gCoreHi + 200

def innerStepUpper (cfg : BkzConfig) (node1 : Nat) : Nat :=
  enumCyclesBoundOf cfg (detLimbBound cfg) node1 +
    insertCyclesCap cfg + w2gCoreHi + 64 * detLimbBound cfg + 1000

def innerResetPhaseUpper (cfg : BkzConfig) (maxDim node1 : Nat) : Nat :=
  (resetFuelMax maxDim + 1) * (4 * (cfg.beta * innerStepUpper cfg node1 + 60)) + trimCheckCap cfg

def stageBPosUpper (cfg : BkzConfig) (maxDim node1 node2 node2Tail pos : Nat) : Nat :=
  if min (pos + cfg.beta) maxDim - pos ≤ 40 then
    enumCyclesBoundOf cfg (hlLimbsAt maxDim (min (pos + cfg.beta) maxDim)) node1 +
      insertCyclesCap cfg + w2gCoreHi + 200
  else
    (cfg.beta - 40) * innerResetPhaseUpper cfg maxDim node1 +
      enumCyclesBoundOf cfg (hlLimbsAt maxDim (min (pos + cfg.beta) maxDim))
        (if pos + cfg.beta ≤ maxDim then node2 else node2Tail) +
      insertCyclesCap cfg + w2gCoreHi + 300

def w2gTotalCyclesUpper (cfg : BkzConfig) (maxDim node1 node2 node2Tail : Nat) : Nat :=
  w2gCoreHi + 400000 +
    cfg.tours1 * (sumRangeNat (stageAStepUpper cfg maxDim node1) (maxDim - 1) + 100) +
    (cfg.tours - cfg.tours1) * (sumRangeNat (stageBPosUpper cfg maxDim node1 node2 node2Tail) (maxDim - 1) + 100)

theorem w2gTotalCyclesCap_le_upper (cfg : BkzConfig) (maxDim node1 node2 node2Tail : Nat) :
    w2gTotalCyclesCap cfg maxDim node1 node2 node2Tail ≤
      w2gTotalCyclesUpper cfg maxDim node1 node2 node2Tail := by
  have hcore : CellRiscv64.coreBudget ≤ w2gCoreHi :=
    le_trans (Nat.le_add_right _ 300000) CellRiscv64.final_room
  have hstA : ∀ pos, stageAStepCap cfg maxDim node1 pos ≤ stageAStepUpper cfg maxDim node1 pos := fun pos => by
    unfold stageAStepCap stageAStepUpper; omega
  have hinner : innerStepCap cfg node1 ≤ innerStepUpper cfg node1 := by
    unfold innerStepCap innerStepUpper; omega
  have hphase : innerResetPhaseCap cfg maxDim node1 ≤ innerResetPhaseUpper cfg maxDim node1 := by
    unfold innerResetPhaseCap innerResetPhaseUpper
    have h1 := Nat.mul_le_mul_left cfg.beta hinner
    have h2 := Nat.mul_le_mul_left 4 (Nat.add_le_add_right h1 60)
    have h3 := Nat.mul_le_mul_left (resetFuelMax maxDim + 1) h2
    omega
  have hstB : ∀ pos, stageBPosCap cfg maxDim node1 node2 node2Tail pos ≤ stageBPosUpper cfg maxDim node1 node2 node2Tail pos := fun pos => by
    unfold stageBPosCap stageBPosUpper
    split_ifs
    · omega
    · have := Nat.mul_le_mul_left (cfg.beta - 40) hphase; omega
    · have := Nat.mul_le_mul_left (cfg.beta - 40) hphase; omega
  have hsumA : stageATourCap cfg maxDim node1 ≤ sumRangeNat (stageAStepUpper cfg maxDim node1) (maxDim - 1) + 100 := by
    unfold stageATourCap
    rw [← sum_range_eq_sumRangeNat]
    exact Nat.add_le_add_right (Finset.sum_le_sum fun pos _ => hstA pos) 100
  have hsumB : stageBTourCap cfg maxDim node1 node2 node2Tail ≤
      sumRangeNat (stageBPosUpper cfg maxDim node1 node2 node2Tail) (maxDim - 1) + 100 := by
    unfold stageBTourCap
    rw [← sum_range_eq_sumRangeNat]
    exact Nat.add_le_add_right (Finset.sum_le_sum fun pos _ => hstB pos) 100
  unfold w2gTotalCyclesCap w2gTotalCyclesUpper
  have hA := Nat.mul_le_mul_left cfg.tours1 hsumA
  have hB := Nat.mul_le_mul_left (cfg.tours - cfg.tours1) hsumB
  omega

private theorem mkSpaceOk (maxDim : Nat) (cfg : BkzConfig) (S a b : Nat)
    (h1 : maxDim ≤ 1024) (h2 : maxDim ≤ cfg.maxDim) (h3 : cfg.valid)
    (h4 : outputLimbs maxDim a b ≤ 9)
    (h5 : 33 * WORD_BITS + 8 * (24016 + inputBytes maxDim maxDim + outputBytes maxDim maxDim a b) +
          8 * totalScratchBytes cfg + 8 ≤ S)
    (h6 : S < 2 ^ 60) : BkzSpaceOk maxDim cfg S a b :=
  ⟨h1, h2, h3, h4, by unfold fixedSpaceBits; rw [bkzImage_byteSize]; exact h5, h6⟩

private theorem postInsertBoundCheck99Geom_mono_k {p k₁ k₂ beta L : Nat}
    (hk : k₁ ≤ k₂) (h : postInsertBoundCheck99Geom p k₂ beta L = true) :
    postInsertBoundCheck99Geom p k₁ beta L = true := by
  unfold postInsertBoundCheck99Geom at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  set s1 := min k₁ beta
  set s2 := min k₂ beta
  have hs12 : s1 - 1 ≤ s2 - 1 := by dsimp [s1, s2]; omega
  have hk12 : k₁ - 1 ≤ k₂ - 1 := by omega
  have h225 : 225 ^ (s1 - 1) * 74 ^ (s2 - 1) ≤ 225 ^ (s2 - 1) * 74 ^ (s1 - 1) := by
    obtain ⟨ds, hds⟩ := Nat.exists_eq_add_of_le hs12
    rw [hds, pow_add, pow_add]
    have hpow : 74 ^ ds ≤ 225 ^ ds := Nat.pow_le_pow_left (by decide) ds
    calc 225 ^ (s1 - 1) * (74 ^ (s1 - 1) * 74 ^ ds)
        = (225 ^ (s1 - 1) * 74 ^ (s1 - 1)) * 74 ^ ds := by ring
      _ ≤ (225 ^ (s1 - 1) * 74 ^ (s1 - 1)) * 225 ^ ds := Nat.mul_le_mul_left _ hpow
      _ = 225 ^ (s1 - 1) * 225 ^ ds * 74 ^ (s1 - 1) := by ring
  have h50 : 50 ^ (k₁ - 1) * 37 ^ (k₂ - 1) ≤ 50 ^ (k₂ - 1) * 37 ^ (k₁ - 1) := by
    obtain ⟨dk, hdk⟩ := Nat.exists_eq_add_of_le hk12
    rw [hdk, pow_add, pow_add]
    have hpow : 37 ^ dk ≤ 50 ^ dk := Nat.pow_le_pow_left (by decide) dk
    calc 50 ^ (k₁ - 1) * (37 ^ (k₁ - 1) * 37 ^ dk)
        = (50 ^ (k₁ - 1) * 37 ^ (k₁ - 1)) * 37 ^ dk := by ring
      _ ≤ (50 ^ (k₁ - 1) * 37 ^ (k₁ - 1)) * 50 ^ dk := Nat.mul_le_mul_left _ hpow
      _ = 50 ^ (k₁ - 1) * 50 ^ dk * 37 ^ (k₁ - 1) := by ring
  have hmul_pos : 0 < 74 ^ (s2 - 1) * 37 ^ (k₂ - 1) :=
    Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _)
  have hprod : (9 * 225 ^ (s1 - 1) * 50 ^ (k₁ - 1) * k₁ * (2 ^ riscvDimensionEntryBits p) ^ 2) *
      (74 ^ (s2 - 1) * 37 ^ (k₂ - 1)) <
      (74 ^ (s1 - 1) * 37 ^ (k₁ - 1) * L ^ 2) * (74 ^ (s2 - 1) * 37 ^ (k₂ - 1)) := by
    calc (9 * 225 ^ (s1 - 1) * 50 ^ (k₁ - 1) * k₁ * (2 ^ riscvDimensionEntryBits p) ^ 2) *
          (74 ^ (s2 - 1) * 37 ^ (k₂ - 1))
        = 9 * (225 ^ (s1 - 1) * 74 ^ (s2 - 1)) * (50 ^ (k₁ - 1) * 37 ^ (k₂ - 1)) * k₁ *
            (2 ^ riscvDimensionEntryBits p) ^ 2 := by ring
      _ ≤ 9 * (225 ^ (s2 - 1) * 74 ^ (s1 - 1)) * (50 ^ (k₂ - 1) * 37 ^ (k₁ - 1)) * k₂ *
            (2 ^ riscvDimensionEntryBits p) ^ 2 := by gcongr
      _ = (9 * 225 ^ (s2 - 1) * 50 ^ (k₂ - 1) * k₂ * (2 ^ riscvDimensionEntryBits p) ^ 2) *
            (74 ^ (s1 - 1) * 37 ^ (k₁ - 1)) := by ring
      _ < (74 ^ (s2 - 1) * 37 ^ (k₂ - 1) * L ^ 2) * (74 ^ (s1 - 1) * 37 ^ (k₁ - 1)) :=
            Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by decide) _))
      _ = (74 ^ (s1 - 1) * 37 ^ (k₁ - 1) * L ^ 2) * (74 ^ (s2 - 1) * 37 ^ (k₂ - 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hprod

/-! ## Section 2: Certified Stage-1 `ChernoffSpec 40` (`c = 20`) & Balanced-LLL Table (`s = 41..64`) -/

private theorem taylor5_pow4_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (1 + (x / 4) + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 + (x / 4) ^ 5 / 120) ^ 4 ≤
      Real.exp x := by
  have hy : 0 ≤ x / 4 := by linarith
  have hsum : 1 + (x / 4) + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 + (x / 4) ^ 5 / 120 ≤
      Real.exp (x / 4) := by
    have h6 := Real.sum_le_exp_of_nonneg hy 6
    simp [Finset.sum_range_succ, Nat.factorial] at h6
    linarith
  have hnn : 0 ≤ 1 + (x / 4) + (x / 4) ^ 2 / 2 + (x / 4) ^ 3 / 6 + (x / 4) ^ 4 / 24 + (x / 4) ^ 5 / 120 := by
    positivity
  have hpow := pow_le_pow_left₀ hnn hsum 4
  rw [← Real.exp_nat_mul] at hpow
  have hmul : (4 : ℝ) * (x / 4) = x := by ring
  simpa [hmul] using hpow

private theorem two_mul_sq_div_cube_sub_one_le {E : ℝ} (hE_gt1 : 1 < E) :
    2 * E ^ 2 / (E ^ 3 - 1) ≤ 2 / (E - 1) := by
  have hE1 : 0 < E - 1 := by linarith
  have hE3 : 0 < E ^ 3 - 1 := by nlinarith [sq_nonneg E]
  rw [div_le_div_iff₀ hE3 hE1]; nlinarith [sq_nonneg E]

private theorem theta3_le_rat_large {c aLo r : Rat} (hc : 0 < c) (haLo : 0 < aLo) (u : Nat)
    (hlo : aLo * (50 : Rat) ^ u ≤ c * (37 : Rat) ^ u)
    (htay : 2 / ((1 + (aLo / 4) + (aLo / 4) ^ 2 / 2 + (aLo / 4) ^ 3 / 6 +
      (aLo / 4) ^ 4 / 24 + (aLo / 4) ^ 5 / 120) ^ 4 - 1) ≤ r - 1) :
    theta3 ((c : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (r : ℝ) := by
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have ha : 0 < (c : ℝ) * (((37 : ℝ) / 50) ^ u) := by positivity
  have haLoR : (0 : ℝ) < (aLo : ℝ) := by exact_mod_cast haLo
  have hloR : (aLo : ℝ) ≤ (c : ℝ) * (((37 : ℝ) / 50) ^ u) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hlo
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at h'
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < (50 : ℝ) ^ u)]
    exact h'
  set E : ℝ := (1 + ((aLo : ℝ) / 4) + ((aLo : ℝ) / 4) ^ 2 / 2 + ((aLo : ℝ) / 4) ^ 3 / 6 +
    ((aLo : ℝ) / 4) ^ 4 / 24 + ((aLo : ℝ) / 4) ^ 5 / 120) ^ 4
  have hE_gt1 : 1 < E := by
    have hbase : 1 < 1 + ((aLo : ℝ) / 4) + ((aLo : ℝ) / 4) ^ 2 / 2 + ((aLo : ℝ) / 4) ^ 3 / 6 +
        ((aLo : ℝ) / 4) ^ 4 / 24 + ((aLo : ℝ) / 4) ^ 5 / 120 := by
      have : 0 ≤ ((aLo : ℝ) / 4) ^ 2 / 2 + ((aLo : ℝ) / 4) ^ 3 / 6 +
          ((aLo : ℝ) / 4) ^ 4 / 24 + ((aLo : ℝ) / 4) ^ 5 / 120 := by positivity
      linarith
    exact one_lt_pow₀ hbase (by decide)
  have hexp : E ≤ Real.exp ((c : ℝ) * (((37 : ℝ) / 50) ^ u)) :=
    (taylor5_pow4_le_exp haLoR.le).trans (Real.exp_le_exp.mpr hloR)
  have hratR : 2 / (E - 1) ≤ (r : ℝ) - 1 := by
    have h' := (Rat.cast_le (K := ℝ)).mpr htay
    simpa only [E, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_one] using h'
  have hE_cub := two_mul_sq_div_cube_sub_one_le hE_gt1
  linarith [theta3_le_of_exp_lower ha hE_gt1 hexp]

private theorem theta3_le_rat_small {c yLo q r : Rat} (hc : 0 < c) (hyLo : 0 < yLo) (hq : 0 ≤ q) (u : Nat)
    (hsq : (3141593 / 1000000 : Rat) * (50 : Rat) ^ u ≤ q ^ 2 * c * (37 : Rat) ^ u)
    (hy : yLo * c * (37 : Rat) ^ u ≤ (98696 / 10000 : Rat) * (50 : Rat) ^ u)
    (hdual : q * (1 + 2 / ((1 + (yLo / 4) + (yLo / 4) ^ 2 / 2 + (yLo / 4) ^ 3 / 6 +
      (yLo / 4) ^ 4 / 24 + (yLo / 4) ^ 5 / 120) ^ 4 - 1)) ≤ r) :
    theta3 ((c : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (r : ℝ) := by
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have ha : 0 < (c : ℝ) * (((37 : ℝ) / 50) ^ u) := by positivity
  have hpi_eq : Real.pi / ((c : ℝ) * (((37 : ℝ) / 50) ^ u)) =
      Real.pi / (c : ℝ) * (((50 : ℝ) / 37) ^ u) := by
    rw [div_pow, div_pow]; field_simp [hcR.ne']
  have hsqrt_le : Real.sqrt (Real.pi / ((c : ℝ) * (((37 : ℝ) / 50) ^ u))) ≤ (q : ℝ) := by
    rw [hpi_eq]; exact sqrt_pi_div_c_alpha_le hc hq u hsq
  have hpi_sq_gt : ((98696 / 10000 : Rat) : ℝ) ≤ Real.pi ^ 2 := by
    have hlo : (3.1415926 : ℝ) < Real.pi := by have := Real.pi_gt_d20; linarith
    norm_num; nlinarith
  have hyLoR : (0 : ℝ) < (yLo : ℝ) := by exact_mod_cast hyLo
  set aR : ℝ := (c : ℝ) * (((37 : ℝ) / 50) ^ u)
  have hyLo_le : (yLo : ℝ) ≤ Real.pi ^ 2 / aR := by
    rw [le_div_iff₀ ha]
    have h' := (Rat.cast_le (K := ℝ)).mpr hy
    simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] at h'
    have hdiv50 : (yLo : ℝ) * aR ≤ ((98696 / 10000 : Rat) : ℝ) := by
      dsimp [aR]
      rw [div_pow, ← mul_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < (50 : ℝ) ^ u)]
      exact h'
    exact hdiv50.trans hpi_sq_gt
  set E : ℝ := (1 + ((yLo : ℝ) / 4) + ((yLo : ℝ) / 4) ^ 2 / 2 + ((yLo : ℝ) / 4) ^ 3 / 6 +
    ((yLo : ℝ) / 4) ^ 4 / 24 + ((yLo : ℝ) / 4) ^ 5 / 120) ^ 4
  have hE_gt1 : 1 < E := by
    have hbase : 1 < 1 + ((yLo : ℝ) / 4) + ((yLo : ℝ) / 4) ^ 2 / 2 + ((yLo : ℝ) / 4) ^ 3 / 6 +
        ((yLo : ℝ) / 4) ^ 4 / 24 + ((yLo : ℝ) / 4) ^ 5 / 120 := by
      have : 0 ≤ ((yLo : ℝ) / 4) ^ 2 / 2 + ((yLo : ℝ) / 4) ^ 3 / 6 +
          ((yLo : ℝ) / 4) ^ 4 / 24 + ((yLo : ℝ) / 4) ^ 5 / 120 := by positivity
      linarith
    exact one_lt_pow₀ hbase (by decide)
  have hexp_le : E ≤ Real.exp (Real.pi ^ 2 / aR) :=
    (taylor5_pow4_le_exp hyLoR.le).trans (Real.exp_le_exp.mpr hyLo_le)
  have hratR : (q : ℝ) * (1 + 2 / (E - 1)) ≤ (r : ℝ) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hdual
    simpa only [E, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow,
      Rat.cast_ofNat, Rat.cast_one] using h'
  have hE_cub := two_mul_sq_div_cube_sub_one_le hE_gt1
  have hqR : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hstep : (q : ℝ) * (1 + 2 * E ^ 2 / (E ^ 3 - 1)) ≤ (q : ℝ) * (1 + 2 / (E - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hqR
  exact ((theta3_le_dual_of_exp_lower ha hsqrt_le hE_gt1 hexp_le).trans hstep).trans hratR

private theorem exp_nat_le (k : Nat) (B : Rat)
    (hB : ((27182818286 / 10000000000 : Rat) ^ k) ≤ B) :
    Real.exp (k : ℝ) ≤ (B : ℝ) := by
  have he : Real.exp 1 ≤ ((27182818286 / 10000000000 : Rat) : ℝ) := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
  rw [hk]
  have hpow : (Real.exp 1) ^ k ≤ (((27182818286 / 10000000000 : Rat) : ℝ)) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he k
  have hBR : (((27182818286 / 10000000000 : Rat) : ℝ)) ^ k ≤ (B : ℝ) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hB; simpa only [Rat.cast_pow] using h'
  exact hpow.trans hBR

private def chernoffHNatR (r : Nat → Nat) : Nat → Nat
  | 0 => 1024
  | 1 => 1024
  | u + 2 => 1024 + (r (u + 1) * chernoffHNatR r (u + 1) + 1023) / 1024

private def chernoffSNatR (r : Nat → Nat) : Nat → Nat
  | 0 => 2048
  | u + 1 => 2048 + chernoffSNatR r u + ((r (u + 1) - 1024) * chernoffHNatR r (u + 1) + 1023) / 1024

private theorem chernoffH_le_natR (r : Nat → Nat) :
    ∀ u, chernoffH (fun k => (r k : Rat) / 1024) u ≤ (chernoffHNatR r u : Rat) / 1024
  | 0 => by simp [chernoffH, chernoffHNatR]
  | 1 => by simp [chernoffH, chernoffHNatR]
  | u + 2 => by
      unfold chernoffH chernoffHNatR
      have ih := chernoffH_le_natR r (u + 1)
      have hmul : ((r (u + 1) : Rat) / 1024) * chernoffH (fun k => (r k : Rat) / 1024) (u + 1) ≤
          ((r (u + 1) : Rat) / 1024) * ((chernoffHNatR r (u + 1) : Rat) / 1024) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      have hdiv : r (u + 1) * chernoffHNatR r (u + 1) ≤
          1024 * ((r (u + 1) * chernoffHNatR r (u + 1) + 1023) / 1024) := by omega
      have hdivQ : ((r (u + 1) * chernoffHNatR r (u + 1) : Nat) : Rat) ≤
          ((1024 * ((r (u + 1) * chernoffHNatR r (u + 1) + 1023) / 1024) : Nat) : Rat) := by
        exact_mod_cast hdiv
      push_cast at hdivQ ⊢; linarith

private theorem chernoffS_le_natR (r : Nat → Nat) :
    ∀ u, chernoffS (fun k => (r k : Rat) / 1024) (fun k => ((r k - 1024 : Nat) : Rat) / 2048) u ≤
      (chernoffSNatR r u : Rat) / 2048
  | 0 => by simp [chernoffS, chernoffSNatR]
  | u + 1 => by
      unfold chernoffS chernoffSNatR
      have ihS := chernoffS_le_natR r u
      have ihH := chernoffH_le_natR r (u + 1)
      have hmul : (((r (u + 1) - 1024 : Nat) : Rat) / 2048) * chernoffH (fun k => (r k : Rat) / 1024) (u + 1) ≤
          (((r (u + 1) - 1024 : Nat) : Rat) / 2048) * ((chernoffHNatR r (u + 1) : Rat) / 1024) :=
        mul_le_mul_of_nonneg_left ihH (by positivity)
      have hdiv : (r (u + 1) - 1024) * chernoffHNatR r (u + 1) ≤
          1024 * (((r (u + 1) - 1024) * chernoffHNatR r (u + 1) + 1023) / 1024) := by omega
      have hdivQ : (((r (u + 1) - 1024) * chernoffHNatR r (u + 1) : Nat) : Rat) ≤
          ((1024 * (((r (u + 1) - 1024) * chernoffHNatR r (u + 1) + 1023) / 1024) : Nat) : Rat) := by
        exact_mod_cast hdiv
      push_cast at hdivQ ⊢; linarith

private theorem theta3_le_nat_tail {cNat qNum u : Nat} (hc : 0 < cNat)
    (hsq : 3141593 * 1048576 * 50 ^ u ≤ 1000000 * cNat * qNum ^ 2 * 37 ^ u)
    (hy20 : 20 * 10000 * cNat * 37 ^ u ≤ 98696 * 50 ^ u)
    (hq_lt : qNum ≤ 10000000) :
    theta3 (((cNat : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ ((((qNum + 1 : Nat) : Rat) / 1024 : Rat) : ℝ) := by
  apply theta3_le_rat_small (c := (cNat : Rat)) (yLo := 20) (q := (qNum : Rat) / 1024)
    (r := ((qNum + 1 : Nat) : Rat) / 1024) (by exact_mod_cast hc) (by decide) (by positivity) u
  · have hQ : ((3141593 * 1048576 * 50 ^ u : Nat) : Rat) ≤
        ((1000000 * cNat * qNum ^ 2 * 37 ^ u : Nat) : Rat) := by exact_mod_cast hsq
    push_cast at hQ
    have : (3141593 / 1000000 : Rat) * 50 ^ u * (1000000 * 1048576) ≤
        ((qNum : Rat) / 1024) ^ 2 * (cNat : Rat) * 37 ^ u * (1000000 * 1048576) := by linarith
    nlinarith
  · have hQ : ((20 * 10000 * cNat * 37 ^ u : Nat) : Rat) ≤ ((98696 * 50 ^ u : Nat) : Rat) := by exact_mod_cast hy20
    push_cast at hQ
    have : (20 : Rat) * (cNat : Rat) * 37 ^ u * 10000 ≤ (98696 / 10000 : Rat) * 50 ^ u * 10000 := by linarith
    nlinarith
  · have hE20 : (2 : Rat) / ((1 + ((20 : Rat) / 4) + ((20 : Rat) / 4) ^ 2 / 2 +
        ((20 : Rat) / 4) ^ 3 / 6 + ((20 : Rat) / 4) ^ 4 / 24 + ((20 : Rat) / 4) ^ 5 / 120) ^ 4 - 1) ≤
        1 / 10000000 := by norm_num
    have hqQ : (qNum : Rat) ≤ 10000000 := by exact_mod_cast hq_lt
    have hq_nn : (0 : Rat) ≤ (qNum : Rat) / 1024 := by positivity
    have hmul : ((qNum : Rat) / 1024) * (1 + (2 : Rat) / ((1 + ((20 : Rat) / 4) +
        ((20 : Rat) / 4) ^ 2 / 2 + ((20 : Rat) / 4) ^ 3 / 6 + ((20 : Rat) / 4) ^ 4 / 24 +
        ((20 : Rat) / 4) ^ 5 / 120) ^ 4 - 1)) ≤ ((qNum : Rat) / 1024) * (1 + 1 / 10000000) :=
      mul_le_mul_of_nonneg_left (by linarith) hq_nn
    push_cast; linarith

private def r20Num : Nat → Nat
  | 0 => 1025 | 1 => 1025 | 2 => 1025 | 3 => 1025 | 4 => 1030 | 5 => 1049 | 6 => 1105 | 7 => 1209
  | 8 => 1366 | 9 => 1577 | 10 => 1830 | 11 => 2128 | 12 => 2473 | 13 => 2875 | 14 => 3341 | 15 => 3884
  | 16 => 4515 | 17 => 5248 | 18 => 6101 | 19 => 7092 | 20 => 8244 | 21 => 9583 | 22 => 11140 | 23 => 12949
  | 24 => 15053 | 25 => 17498 | 26 => 20341 | 27 => 23646 | 28 => 27488 | 29 => 31954 | 30 => 37145 | 31 => 43180
  | 32 => 50196 | 33 => 58351 | 34 => 67831 | 35 => 78852 | 36 => 91663 | 37 => 106556 | 38 => 123869 | 39 => 143995
  | _ => 1024

private def r20TailCheck (u : Nat) : Bool :=
  if u < 13 then true
  else
    let q := r20Num u - 1
    decide (1024 ≤ r20Num u ∧ r20Num u = q + 1 ∧ q ≤ 10000000 ∧
      3141593 * 1048576 * 50 ^ u ≤ 1000000 * 20 * q ^ 2 * 37 ^ u ∧
      20 * 10000 * 20 * 37 ^ u ≤ 98696 * 50 ^ u)

private theorem r20TailCheck_all : (List.range 40).all r20TailCheck = true := by decide

private theorem r20_ge_1024 (u : Nat) : 1024 ≤ r20Num u := by
  by_cases h : u < 40
  · have : (List.range 40).all (fun k => decide (1024 ≤ r20Num k)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this u (List.mem_range.mpr h))
  · have : r20Num u = 1024 := by unfold r20Num; split <;> omega
    omega

private theorem r20_spec (u : Nat) (hu : u < 40) :
    theta3 (((20 : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((r20Num u : Rat) / 1024 : Rat) : ℝ) := by
  by_cases h13 : u < 13
  · interval_cases u
    · exact theta3_le_rat_large (c := 20) (aLo := 20) (r := 1025 / 1024) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 947 / 64) (r := 1025 / 1024) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 2803 / 256) (r := 1025 / 1024) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 1037 / 128) (r := 1025 / 1024) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 1535 / 256) (r := 1030 / 1024) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 71 / 16) (r := 1049 / 1024) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 105 / 32) (r := 1105 / 1024) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 4) (q := 1165 / 1024) (r := 1209 / 1024) (by norm_num) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 87 / 16) (q := 1354 / 1024) (r := 1366 / 1024) (by norm_num) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 59 / 8) (q := 1574 / 1024) (r := 1577 / 1024) (by norm_num) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 10) (q := 1829 / 1024) (r := 1830 / 1024) (by norm_num) (by norm_num) (by norm_num) 10 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 27 / 2) (q := 2127 / 1024) (r := 2128 / 1024) (by norm_num) (by norm_num) (by norm_num) 11 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 73 / 4) (q := 2472 / 1024) (r := 2473 / 1024) (by norm_num) (by norm_num) (by norm_num) 12 (by norm_num) (by norm_num) (by norm_num)
  · have hchk := List.all_eq_true.mp r20TailCheck_all u (List.mem_range.mpr hu)
    unfold r20TailCheck at hchk; simp only [h13, ↓reduceIte] at hchk
    rcases of_decide_eq_true hchk with ⟨_, hq1, hq_lt, hsq, hy20⟩
    have hth := theta3_le_nat_tail (cNat := 20) (qNum := r20Num u - 1) (u := u) (by decide) hsq hy20 hq_lt
    rwa [← hq1] at hth

private def fZ20 (u : Nat) : Rat := (r20Num u : Rat) / 1024
private def fP20 (u : Nat) : Rat := ((r20Num u - 1024 : Nat) : Rat) / 2048

private theorem exp20_le : Real.exp ((20 : Rat) : ℝ) ≤ ((485165196 : Rat) : ℝ) := by
  simpa using exp_nat_le 20 485165196 (by norm_num)

def chernoffSpec40Tight : ChernoffSpec 40 where
  c := 20
  hc_pos := by decide
  fZ := fZ20
  fP := fP20
  hfZ_nn := fun _ => by unfold fZ20; positivity
  hfP_nn := fun _ => by unfold fP20; positivity
  hfZ := fun u hu => r20_spec u hu
  hfP := fun u hu => by
    have h := r20_spec u hu
    have hge := r20_ge_1024 u
    have hsub : ((r20Num u - 1024 : Nat) : ℝ) = (r20Num u : ℝ) - 1024 := by
      simpa using (Nat.cast_sub hge : ((r20Num u - 1024 : Nat) : ℝ) = (r20Num u : ℝ) - (1024 : Nat))
    unfold fP20; push_cast at h ⊢; rw [hsub]; linarith
  nodeUB := (485165196 * chernoffSNatR r20Num 39 + 2047) / 2048
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ20 fP20 39 : ℝ) := by
      have h1 := chernoffS_ge_one fZ20 fP20 (fun _ => by unfold fZ20; positivity)
        (fun _ => by unfold fP20; positivity) 39
      have h1R : (1 : ℝ) ≤ (chernoffS fZ20 fP20 39 : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.exp ((20 : Rat) : ℝ) * (chernoffS fZ20 fP20 39 : ℝ) ≤
        ((485165196 : Rat) : ℝ) * (chernoffS fZ20 fP20 39 : ℝ) :=
      mul_le_mul_of_nonneg_right exp20_le hSnn
    have hS : chernoffS fZ20 fP20 39 ≤ (chernoffSNatR r20Num 39 : Rat) / 2048 :=
      chernoffS_le_natR r20Num 39
    have hdiv : 485165196 * chernoffSNatR r20Num 39 ≤
        2048 * ((485165196 * chernoffSNatR r20Num 39 + 2047) / 2048) := by omega
    have hdivQ : ((485165196 * chernoffSNatR r20Num 39 : Nat) : Rat) ≤
        ((2048 * ((485165196 * chernoffSNatR r20Num 39 + 2047) / 2048) : Nat) : Rat) := by
      exact_mod_cast hdiv
    have hQ : (485165196 : Rat) * chernoffS fZ20 fP20 39 ≤
        (((485165196 * chernoffSNatR r20Num 39 + 2047) / 2048 : Nat) : Rat) := by
      have h1 : (485165196 : Rat) * chernoffS fZ20 fP20 39 ≤
          (485165196 : Rat) * ((chernoffSNatR r20Num 39 : Rat) / 2048) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
      push_cast at hdivQ; linarith
    have hR : ((485165196 : Rat) : ℝ) * (chernoffS fZ20 fP20 39 : ℝ) ≤
        (((485165196 * chernoffSNatR r20Num 39 + 2047) / 2048 : Nat) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa only [Rat.cast_mul, Rat.cast_natCast] using h'
    exact hmul.trans hR

def gNumW2 : Nat → Nat
  | 41 => 25273 | 42 => 26147 | 43 => 26996 | 44 => 27827
  | 45 => 28642 | 46 => 29446 | 47 => 30240 | 48 => 31028
  | 49 => 31811 | 50 => 32592 | 51 => 33372 | 52 => 34154
  | 53 => 34939 | 54 => 35729 | 55 => 36526 | 56 => 37331
  | 57 => 38146 | 58 => 38974 | 59 => 39816 | 60 => 40674
  | 61 => 41551 | 62 => 42449 | 63 => 43371 | 64 => 44320
  | 65 => 45298 | 66 => 46309 | 67 => 47356 | 68 => 48445
  | 69 => 49579 | 70 => 50763 | 71 => 52003 | 72 => 53305
  | _ => 10000

def gDenW2 : Nat → Nat := fun _ => 10000

private theorem gPosW2 (s : Nat) (h1 : 40 < s) (h2 : s ≤ 72) : 0 < gNumW2 s ∧ 0 < gDenW2 s := by
  have hall : (List.range 73).all (fun i => if 40 < i then decide (0 < gNumW2 i ∧ 0 < gDenW2 i) else true) = true := by decide
  have h := List.all_eq_true.mp hall s (List.mem_range.mpr (by omega))
  simp only [h1, ↓reduceIte] at h; exact of_decide_eq_true h

private theorem expChkW2_all :
    (List.range 73).all (fun s =>
      if 40 < s then expHalfFixedCheck ((gsIterList s 40 2525888 lnGbCENat64 4).getD 1 0) (gNumW2 s) (gDenW2 s)
      else true) = true := by decide

private theorem expChkW2 (s : Nat) (h1 : 40 < s) (h2 : s ≤ 72) :
    expHalfFixedCheck ((gsIterList s 40 2525888 lnGbCENat64 4).getD 1 0) (gNumW2 s) (gDenW2 s) = true := by
  have h := List.all_eq_true.mp expChkW2_all s (List.mem_range.mpr (by omega))
  simpa only [h1, ↓reduceIte] using h

def node2_62 : Nat := 1249487056176800688314860183542369607306596104730040
def node2_63 : Nat := 1249487056176800688314860183542369607306596104730040
def node2_64 : Nat := 144577966809785553266678759835830779355464541133589880
def node2_66 : Nat := 74306315508592737418911735981386339264847562751183012419
def node2_67 : Nat := 5781045126002995884687335328666213638627276909322857373294

private theorem precondChk_62_all :
    (List.range 63).all (fun s => if 40 < s then precondCheck3SetNat s (gNumW2 s) (gDenW2 s) node2_62 else true) = true := by decide

private theorem precondChk_63_all :
    (List.range 64).all (fun s => if 40 < s then precondCheck3SetNat s (gNumW2 s) (gDenW2 s) node2_63 else true) = true := by decide

private theorem precondChk_64_all :
    (List.range 65).all (fun s => if 40 < s then precondCheck3SetNat s (gNumW2 s) (gDenW2 s) node2_64 else true) = true := by decide

private theorem precondChk_66_all :
    (List.range 67).all (fun s => if 40 < s then precondCheck3SetNat s (gNumW2 s) (gDenW2 s) node2_66 else true) = true := by decide

private theorem precondChk_67_all :
    (List.range 68).all (fun s => if 40 < s then precondCheck3SetNat s (gNumW2 s) (gDenW2 s) node2_67 else true) = true := by decide

private theorem precondChk_62 (s : Nat) (h1 : 40 < s) (h2 : s < 63) :
    precondCheck3SetNat s (gNumW2 s) (gDenW2 s) node2_62 = true := by
  have h := List.all_eq_true.mp precondChk_62_all s (List.mem_range.mpr (by omega))
  simpa only [h1, ↓reduceIte] using h

private theorem precondChk_63 (s : Nat) (h1 : 40 < s) (h2 : s ≤ 63) :
    precondCheck3SetNat s (gNumW2 s) (gDenW2 s) node2_63 = true := by
  have h := List.all_eq_true.mp precondChk_63_all s (List.mem_range.mpr (by omega))
  simpa only [h1, ↓reduceIte] using h

private theorem precondChk_64 (s : Nat) (h1 : 40 < s) (h2 : s ≤ 64) :
    precondCheck3SetNat s (gNumW2 s) (gDenW2 s) node2_64 = true := by
  have h := List.all_eq_true.mp precondChk_64_all s (List.mem_range.mpr (by omega))
  simpa only [h1, ↓reduceIte] using h

private theorem precondChk_66 (s : Nat) (h1 : 40 < s) (h2 : s ≤ 66) :
    precondCheck3SetNat s (gNumW2 s) (gDenW2 s) node2_66 = true := by
  have h := List.all_eq_true.mp precondChk_66_all s (List.mem_range.mpr (by omega))
  simpa only [h1, ↓reduceIte] using h

private theorem precondChk_67 (s : Nat) (h1 : 40 < s) (h2 : s ≤ 67) :
    precondCheck3SetNat s (gNumW2 s) (gDenW2 s) node2_67 = true := by
  have h := List.all_eq_true.mp precondChk_67_all s (List.mem_range.mpr (by omega))
  simpa only [h1, ↓reduceIte] using h

/-! ## Section 3: All 13 Milestone-2 Certified Targets (`dim-128..1024`) -/

def cfg_w2g_dim128 : BkzConfig := ⟨128, 64, 72, 48⟩
def cycleBound_w2g_dim128 : Nat := 4483153706786820672677759412616295800849606471116485313801198752633464091
def spaceBound_w2g_dim128 : Nat := 2379594068744

theorem cert_w2g_dim128 :
    RiscvPrefixCertificate 128 (bkzImage cfg_w2g_dim128)
      cycleBound_w2g_dim128 spaceBound_w2g_dim128 950 100 :=
  w2g_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := by unfold cycleBound_w2g_dim128 MAX_CYCLES; decide)
    (hmult := by decide)
    (hs := mkSpaceOk 128 cfg_w2g_dim128 spaceBound_w2g_dim128 950 100
      (by decide) (by decide) (by unfold cfg_w2g_dim128 BkzConfig.valid; decide)
      (by decide) (by unfold spaceBound_w2g_dim128 cfg_w2g_dim128; decide)
      (by unfold spaceBound_w2g_dim128; decide))
    (hβ40 := by decide) (hβ64 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch1 := chernoffSpec40Tight) (node2 := node2_64) (node2Tail := node2_63)
    (hch1_le_tail := by unfold chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_63; decide)
    (htail_le_node2 := by unfold node2_63 node2_64; decide)
    (gNum := gNumW2) (gDen := gDenW2)
    (hgPos := fun s h1 h2 => gPosW2 s h1 (h2.trans (by decide)))
    (hExpChk := fun s h1 h2 => expChkW2 s h1 (h2.trans (by decide)))
    (hPrecondFull := fun s h1 h2 => precondChk_64 s h1 h2)
    (hPrecondTail := fun s h1 h2 => precondChk_63 s h1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h2 (by decide))))
    (hpost40 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hpost2 := Or.inl (fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide)))
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRel_hermiteShortVector_ce64_gs (n := 128) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce64_64_le_40 (by decide) 950 100 target_w2_dim128 basis hdet bOut hprog)
    (hbudget := (w2gTotalCyclesCap_le_upper cfg_w2g_dim128 128 chernoffSpec40Tight.nodeUB node2_64 node2_63).trans (by
      unfold w2gTotalCyclesUpper sumRangeNat stageAStepUpper stageBPosUpper innerResetPhaseUpper
        innerStepUpper trimCheckCap resetFuelMax insertCyclesCap enumCyclesBoundOf enumNodeCycles
        blk03CyclesBound blk04CyclesBound blk07CyclesBound blk07BodyBound blk08CyclesBound
        blk09CyclesBound blk10CyclesBound blk13CyclesBound blk14CyclesBound detLimbBound hlLimbsAt
        chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_64 node2_63
        w2gCoreHi cfg_w2g_dim128 cycleBound_w2g_dim128
      decide))

def cfg_w2g_dim160 : BkzConfig := ⟨160, 64, 96, 72⟩
def cycleBound_w2g_dim160 : Nat := 12434852602109637513770181788852964784570343844939514221770070522904156547
def spaceBound_w2g_dim160 : Nat := 2380183971848

theorem cert_w2g_dim160 :
    RiscvPrefixCertificate 160 (bkzImage cfg_w2g_dim160)
      cycleBound_w2g_dim160 spaceBound_w2g_dim160 1624 100 :=
  w2g_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := by unfold cycleBound_w2g_dim160 MAX_CYCLES; decide)
    (hmult := by decide)
    (hs := mkSpaceOk 160 cfg_w2g_dim160 spaceBound_w2g_dim160 1624 100
      (by decide) (by decide) (by unfold cfg_w2g_dim160 BkzConfig.valid; decide)
      (by decide) (by unfold spaceBound_w2g_dim160 cfg_w2g_dim160; decide)
      (by unfold spaceBound_w2g_dim160; decide))
    (hβ40 := by decide) (hβ64 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch1 := chernoffSpec40Tight) (node2 := node2_64) (node2Tail := node2_63)
    (hch1_le_tail := by unfold chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_63; decide)
    (htail_le_node2 := by unfold node2_63 node2_64; decide)
    (gNum := gNumW2) (gDen := gDenW2)
    (hgPos := fun s h1 h2 => gPosW2 s h1 (h2.trans (by decide)))
    (hExpChk := fun s h1 h2 => expChkW2 s h1 (h2.trans (by decide)))
    (hPrecondFull := fun s h1 h2 => precondChk_64 s h1 h2)
    (hPrecondTail := fun s h1 h2 => precondChk_63 s h1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h2 (by decide))))
    (hpost40 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hpost2 := Or.inl (fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide)))
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRel_hermiteShortVector_ce64_gs (n := 160) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce64_64_le_40 (by decide) 1624 100 target_w2_dim160 basis hdet bOut hprog)
    (hbudget := (w2gTotalCyclesCap_le_upper cfg_w2g_dim160 160 chernoffSpec40Tight.nodeUB node2_64 node2_63).trans (by
      unfold w2gTotalCyclesUpper sumRangeNat stageAStepUpper stageBPosUpper innerResetPhaseUpper
        innerStepUpper trimCheckCap resetFuelMax insertCyclesCap enumCyclesBoundOf enumNodeCycles
        blk03CyclesBound blk04CyclesBound blk07CyclesBound blk07BodyBound blk08CyclesBound
        blk09CyclesBound blk10CyclesBound blk13CyclesBound blk14CyclesBound detLimbBound hlLimbsAt
        chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_64 node2_63
        w2gCoreHi cfg_w2g_dim160 cycleBound_w2g_dim160
      decide))

def cfg_w2g_dim192 : BkzConfig := ⟨192, 64, 116, 84⟩
def cycleBound_w2g_dim192 : Nat := 37834430057495463659954750303671659900188334132730589966416346785175977191
def spaceBound_w2g_dim192 : Nat := 2380776357128

theorem cert_w2g_dim192 :
    RiscvPrefixCertificate 192 (bkzImage cfg_w2g_dim192)
      cycleBound_w2g_dim192 spaceBound_w2g_dim192 2788 100 :=
  w2g_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := by unfold cycleBound_w2g_dim192 MAX_CYCLES; decide)
    (hmult := by decide)
    (hs := mkSpaceOk 192 cfg_w2g_dim192 spaceBound_w2g_dim192 2788 100
      (by decide) (by decide) (by unfold cfg_w2g_dim192 BkzConfig.valid; decide)
      (by decide) (by unfold spaceBound_w2g_dim192 cfg_w2g_dim192; decide)
      (by unfold spaceBound_w2g_dim192; decide))
    (hβ40 := by decide) (hβ64 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch1 := chernoffSpec40Tight) (node2 := node2_64) (node2Tail := node2_63)
    (hch1_le_tail := by unfold chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_63; decide)
    (htail_le_node2 := by unfold node2_63 node2_64; decide)
    (gNum := gNumW2) (gDen := gDenW2)
    (hgPos := fun s h1 h2 => gPosW2 s h1 (h2.trans (by decide)))
    (hExpChk := fun s h1 h2 => expChkW2 s h1 (h2.trans (by decide)))
    (hPrecondFull := fun s h1 h2 => precondChk_64 s h1 h2)
    (hPrecondTail := fun s h1 h2 => precondChk_63 s h1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h2 (by decide))))
    (hpost40 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hpost2 := Or.inl (fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide)))
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRel_hermiteShortVector_ce64_gs (n := 192) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce64_64_le_40 (by decide) 2788 100 target_w2_dim192 basis hdet bOut hprog)
    (hbudget := (w2gTotalCyclesCap_le_upper cfg_w2g_dim192 192 chernoffSpec40Tight.nodeUB node2_64 node2_63).trans (by
      unfold w2gTotalCyclesUpper sumRangeNat stageAStepUpper stageBPosUpper innerResetPhaseUpper
        innerStepUpper trimCheckCap resetFuelMax insertCyclesCap enumCyclesBoundOf enumNodeCycles
        blk03CyclesBound blk04CyclesBound blk07CyclesBound blk07BodyBound blk08CyclesBound
        blk09CyclesBound blk10CyclesBound blk13CyclesBound blk14CyclesBound detLimbBound hlLimbsAt
        chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_64 node2_63
        w2gCoreHi cfg_w2g_dim192 cycleBound_w2g_dim192
      decide))

def cfg_w2g_dim208 : BkzConfig := ⟨208, 64, 128, 96⟩
def cycleBound_w2g_dim208 : Nat := 54366472328454487423119947037211992209662350762616577598499941954513227971
def spaceBound_w2g_dim208 : Nat := 2381071828872

theorem cert_w2g_dim208 :
    RiscvPrefixCertificate 208 (bkzImage cfg_w2g_dim208)
      cycleBound_w2g_dim208 spaceBound_w2g_dim208 3657 100 :=
  w2g_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := by unfold cycleBound_w2g_dim208 MAX_CYCLES; decide)
    (hmult := by decide)
    (hs := mkSpaceOk 208 cfg_w2g_dim208 spaceBound_w2g_dim208 3657 100
      (by decide) (by decide) (by unfold cfg_w2g_dim208 BkzConfig.valid; decide)
      (by decide) (by unfold spaceBound_w2g_dim208 cfg_w2g_dim208; decide)
      (by unfold spaceBound_w2g_dim208; decide))
    (hβ40 := by decide) (hβ64 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch1 := chernoffSpec40Tight) (node2 := node2_64) (node2Tail := node2_63)
    (hch1_le_tail := by unfold chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_63; decide)
    (htail_le_node2 := by unfold node2_63 node2_64; decide)
    (gNum := gNumW2) (gDen := gDenW2)
    (hgPos := fun s h1 h2 => gPosW2 s h1 (h2.trans (by decide)))
    (hExpChk := fun s h1 h2 => expChkW2 s h1 (h2.trans (by decide)))
    (hPrecondFull := fun s h1 h2 => precondChk_64 s h1 h2)
    (hPrecondTail := fun s h1 h2 => precondChk_63 s h1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h2 (by decide))))
    (hpost40 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hpost2 := Or.inl (fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide)))
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRel_hermiteShortVector_ce64_gs (n := 208) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce64_64_le_40 (by decide) 3657 100 target_w2_dim208 basis hdet bOut hprog)
    (hbudget := (w2gTotalCyclesCap_le_upper cfg_w2g_dim208 208 chernoffSpec40Tight.nodeUB node2_64 node2_63).trans (by
      unfold w2gTotalCyclesUpper sumRangeNat stageAStepUpper stageBPosUpper innerResetPhaseUpper
        innerStepUpper trimCheckCap resetFuelMax insertCyclesCap enumCyclesBoundOf enumNodeCycles
        blk03CyclesBound blk04CyclesBound blk07CyclesBound blk07BodyBound blk08CyclesBound
        blk09CyclesBound blk10CyclesBound blk13CyclesBound blk14CyclesBound detLimbBound hlLimbsAt
        chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_64 node2_63
        w2gCoreHi cfg_w2g_dim208 cycleBound_w2g_dim208
      decide))

def cfg_w2g_dim224 : BkzConfig := ⟨224, 64, 160, 120⟩
def cycleBound_w2g_dim224 : Nat := 95134944390514573429386737966027517614307356140287589824563615093272670995
def spaceBound_w2g_dim224 : Nat := 2381367366152

theorem cert_w2g_dim224 :
    RiscvPrefixCertificate 224 (bkzImage cfg_w2g_dim224)
      cycleBound_w2g_dim224 spaceBound_w2g_dim224 4800 100 :=
  w2g_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := by unfold cycleBound_w2g_dim224 MAX_CYCLES; decide)
    (hmult := by decide)
    (hs := mkSpaceOk 224 cfg_w2g_dim224 spaceBound_w2g_dim224 4800 100
      (by decide) (by decide) (by unfold cfg_w2g_dim224 BkzConfig.valid; decide)
      (by decide) (by unfold spaceBound_w2g_dim224 cfg_w2g_dim224; decide)
      (by unfold spaceBound_w2g_dim224; decide))
    (hβ40 := by decide) (hβ64 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch1 := chernoffSpec40Tight) (node2 := node2_64) (node2Tail := node2_63)
    (hch1_le_tail := by unfold chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_63; decide)
    (htail_le_node2 := by unfold node2_63 node2_64; decide)
    (gNum := gNumW2) (gDen := gDenW2)
    (hgPos := fun s h1 h2 => gPosW2 s h1 (h2.trans (by decide)))
    (hExpChk := fun s h1 h2 => expChkW2 s h1 (h2.trans (by decide)))
    (hPrecondFull := fun s h1 h2 => precondChk_64 s h1 h2)
    (hPrecondTail := fun s h1 h2 => precondChk_63 s h1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h2 (by decide))))
    (hpost40 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hpost2 := Or.inl (fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide)))
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRel_hermiteShortVector_ce64_gs (n := 224) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce64_64_le_40 (by decide) 4800 100 target_w2_dim224 basis hdet bOut hprog)
    (hbudget := (w2gTotalCyclesCap_le_upper cfg_w2g_dim224 224 chernoffSpec40Tight.nodeUB node2_64 node2_63).trans (by
      unfold w2gTotalCyclesUpper sumRangeNat stageAStepUpper stageBPosUpper innerResetPhaseUpper
        innerStepUpper trimCheckCap resetFuelMax insertCyclesCap enumCyclesBoundOf enumNodeCycles
        blk03CyclesBound blk04CyclesBound blk07CyclesBound blk07BodyBound blk08CyclesBound
        blk09CyclesBound blk10CyclesBound blk13CyclesBound blk14CyclesBound detLimbBound hlLimbsAt
        chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_64 node2_63
        w2gCoreHi cfg_w2g_dim224 cycleBound_w2g_dim224
      decide))

def cfg_w2g_dim256 : BkzConfig := ⟨256, 64, 192, 144⟩
def cycleBound_w2g_dim256 : Nat := 212043835343882888087129383680069221992543129341755238390326471237602520771
def spaceBound_w2g_dim256 : Nat := 2381958637320

theorem cert_w2g_dim256 :
    RiscvPrefixCertificate 256 (bkzImage cfg_w2g_dim256)
      cycleBound_w2g_dim256 spaceBound_w2g_dim256 8277 100 :=
  w2g_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := by unfold cycleBound_w2g_dim256 MAX_CYCLES; decide)
    (hmult := by decide)
    (hs := mkSpaceOk 256 cfg_w2g_dim256 spaceBound_w2g_dim256 8277 100
      (by decide) (by decide) (by unfold cfg_w2g_dim256 BkzConfig.valid; decide)
      (by decide) (by unfold spaceBound_w2g_dim256 cfg_w2g_dim256; decide)
      (by unfold spaceBound_w2g_dim256; decide))
    (hβ40 := by decide) (hβ64 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch1 := chernoffSpec40Tight) (node2 := node2_64) (node2Tail := node2_63)
    (hch1_le_tail := by unfold chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_63; decide)
    (htail_le_node2 := by unfold node2_63 node2_64; decide)
    (gNum := gNumW2) (gDen := gDenW2)
    (hgPos := fun s h1 h2 => gPosW2 s h1 (h2.trans (by decide)))
    (hExpChk := fun s h1 h2 => expChkW2 s h1 (h2.trans (by decide)))
    (hPrecondFull := fun s h1 h2 => precondChk_64 s h1 h2)
    (hPrecondTail := fun s h1 h2 => precondChk_63 s h1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h2 (by decide))))
    (hpost40 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hpost2 := Or.inl (fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide)))
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRel_hermiteShortVector_ce64_gs (n := 256) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce64_64_le_40 (by decide) 8277 100 target_w2_dim256 basis hdet bOut hprog)
    (hbudget := (w2gTotalCyclesCap_le_upper cfg_w2g_dim256 256 chernoffSpec40Tight.nodeUB node2_64 node2_63).trans (by
      unfold w2gTotalCyclesUpper sumRangeNat stageAStepUpper stageBPosUpper innerResetPhaseUpper
        innerStepUpper trimCheckCap resetFuelMax insertCyclesCap enumCyclesBoundOf enumNodeCycles
        blk03CyclesBound blk04CyclesBound blk07CyclesBound blk07BodyBound blk08CyclesBound
        blk09CyclesBound blk10CyclesBound blk13CyclesBound blk14CyclesBound detLimbBound hlLimbsAt
        chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_64 node2_63
        w2gCoreHi cfg_w2g_dim256 cycleBound_w2g_dim256
      decide))

def cfg_w2g_dim320 : BkzConfig := ⟨320, 64, 280, 216⟩
def cycleBound_w2g_dim320 : Nat := 787100167918449727966990286350670514348552471687359456470171193491051916731
def spaceBound_w2g_dim320 : Nat := 2383141966088

theorem cert_w2g_dim320 :
    RiscvPrefixCertificate 320 (bkzImage cfg_w2g_dim320)
      cycleBound_w2g_dim320 spaceBound_w2g_dim320 24689 100 :=
  w2g_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := by unfold cycleBound_w2g_dim320 MAX_CYCLES; decide)
    (hmult := by decide)
    (hs := mkSpaceOk 320 cfg_w2g_dim320 spaceBound_w2g_dim320 24689 100
      (by decide) (by decide) (by unfold cfg_w2g_dim320 BkzConfig.valid; decide)
      (by decide) (by unfold spaceBound_w2g_dim320 cfg_w2g_dim320; decide)
      (by unfold spaceBound_w2g_dim320; decide))
    (hβ40 := by decide) (hβ64 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch1 := chernoffSpec40Tight) (node2 := node2_64) (node2Tail := node2_63)
    (hch1_le_tail := by unfold chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_63; decide)
    (htail_le_node2 := by unfold node2_63 node2_64; decide)
    (gNum := gNumW2) (gDen := gDenW2)
    (hgPos := fun s h1 h2 => gPosW2 s h1 (h2.trans (by decide)))
    (hExpChk := fun s h1 h2 => expChkW2 s h1 (h2.trans (by decide)))
    (hPrecondFull := fun s h1 h2 => precondChk_64 s h1 h2)
    (hPrecondTail := fun s h1 h2 => precondChk_63 s h1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h2 (by decide))))
    (hpost40 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hpost2 := Or.inl (fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide)))
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRel_hermiteShortVector_ce64_gs (n := 320) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce64_64_le_40 (by decide) 24689 100 target_w2_dim320 basis hdet bOut hprog)
    (hbudget := (w2gTotalCyclesCap_le_upper cfg_w2g_dim320 320 chernoffSpec40Tight.nodeUB node2_64 node2_63).trans (by
      unfold w2gTotalCyclesUpper sumRangeNat stageAStepUpper stageBPosUpper innerResetPhaseUpper
        innerStepUpper trimCheckCap resetFuelMax insertCyclesCap enumCyclesBoundOf enumNodeCycles
        blk03CyclesBound blk04CyclesBound blk07CyclesBound blk07BodyBound blk08CyclesBound
        blk09CyclesBound blk10CyclesBound blk13CyclesBound blk14CyclesBound detLimbBound hlLimbsAt
        chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_64 node2_63
        w2gCoreHi cfg_w2g_dim320 cycleBound_w2g_dim320
      decide))

def cfg_w2g_dim400 : BkzConfig := ⟨400, 64, 412, 324⟩
def cycleBound_w2g_dim400 : Nat := 3050200097332907257606517386400633460831340053411094763138545631187549989343
def spaceBound_w2g_dim400 : Nat := 2384622627208

theorem cert_w2g_dim400 :
    RiscvPrefixCertificate 400 (bkzImage cfg_w2g_dim400)
      cycleBound_w2g_dim400 spaceBound_w2g_dim400 97080 100 :=
  w2g_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := by unfold cycleBound_w2g_dim400 MAX_CYCLES; decide)
    (hmult := by decide)
    (hs := mkSpaceOk 400 cfg_w2g_dim400 spaceBound_w2g_dim400 97080 100
      (by decide) (by decide) (by unfold cfg_w2g_dim400 BkzConfig.valid; decide)
      (by decide) (by unfold spaceBound_w2g_dim400 cfg_w2g_dim400; decide)
      (by unfold spaceBound_w2g_dim400; decide))
    (hβ40 := by decide) (hβ64 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch1 := chernoffSpec40Tight) (node2 := node2_64) (node2Tail := node2_63)
    (hch1_le_tail := by unfold chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_63; decide)
    (htail_le_node2 := by unfold node2_63 node2_64; decide)
    (gNum := gNumW2) (gDen := gDenW2)
    (hgPos := fun s h1 h2 => gPosW2 s h1 (h2.trans (by decide)))
    (hExpChk := fun s h1 h2 => expChkW2 s h1 (h2.trans (by decide)))
    (hPrecondFull := fun s h1 h2 => precondChk_64 s h1 h2)
    (hPrecondTail := fun s h1 h2 => precondChk_63 s h1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h2 (by decide))))
    (hpost40 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hpost2 := Or.inl (fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide)))
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRel_hermiteShortVector_ce64_gs (n := 400) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce64_64_le_40 (by decide) 97080 100 target_w2_dim400 basis hdet bOut hprog)
    (hbudget := (w2gTotalCyclesCap_le_upper cfg_w2g_dim400 400 chernoffSpec40Tight.nodeUB node2_64 node2_63).trans (by
      unfold w2gTotalCyclesUpper sumRangeNat stageAStepUpper stageBPosUpper innerResetPhaseUpper
        innerStepUpper trimCheckCap resetFuelMax insertCyclesCap enumCyclesBoundOf enumNodeCycles
        blk03CyclesBound blk04CyclesBound blk07CyclesBound blk07BodyBound blk08CyclesBound
        blk09CyclesBound blk10CyclesBound blk13CyclesBound blk14CyclesBound detLimbBound hlLimbsAt
        chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_64 node2_63
        w2gCoreHi cfg_w2g_dim400 cycleBound_w2g_dim400
      decide))

def cfg_w2g_dim512 : BkzConfig := ⟨512, 64, 672, 528⟩
def cycleBound_w2g_dim512 : Nat := 16020819036708078983521628862993726119269891618270092782968501022281647202595
def spaceBound_w2g_dim512 : Nat := 2386715053832

theorem cert_w2g_dim512 :
    RiscvPrefixCertificate 512 (bkzImage cfg_w2g_dim512)
      cycleBound_w2g_dim512 spaceBound_w2g_dim512 6621 1 :=
  w2g_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := by unfold cycleBound_w2g_dim512 MAX_CYCLES; decide)
    (hmult := by decide)
    (hs := mkSpaceOk 512 cfg_w2g_dim512 spaceBound_w2g_dim512 6621 1
      (by decide) (by decide) (by unfold cfg_w2g_dim512 BkzConfig.valid; decide)
      (by decide) (by unfold spaceBound_w2g_dim512 cfg_w2g_dim512; decide)
      (by unfold spaceBound_w2g_dim512; decide))
    (hβ40 := by decide) (hβ64 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch1 := chernoffSpec40Tight) (node2 := node2_64) (node2Tail := node2_63)
    (hch1_le_tail := by unfold chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_63; decide)
    (htail_le_node2 := by unfold node2_63 node2_64; decide)
    (gNum := gNumW2) (gDen := gDenW2)
    (hgPos := fun s h1 h2 => gPosW2 s h1 (h2.trans (by decide)))
    (hExpChk := fun s h1 h2 => expChkW2 s h1 (h2.trans (by decide)))
    (hPrecondFull := fun s h1 h2 => precondChk_64 s h1 h2)
    (hPrecondTail := fun s h1 h2 => precondChk_63 s h1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h2 (by decide))))
    (hpost40 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hpost2 := Or.inl (fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide)))
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRel_hermiteShortVector_ce64_gs (n := 512) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce64_64_le_40 (by decide) 6621 1 target_w2_dim512 basis hdet bOut hprog)
    (hbudget := (w2gTotalCyclesCap_le_upper cfg_w2g_dim512 512 chernoffSpec40Tight.nodeUB node2_64 node2_63).trans (by
      unfold w2gTotalCyclesUpper sumRangeNat stageAStepUpper stageBPosUpper innerResetPhaseUpper
        innerStepUpper trimCheckCap resetFuelMax insertCyclesCap enumCyclesBoundOf enumNodeCycles
        blk03CyclesBound blk04CyclesBound blk07CyclesBound blk07BodyBound blk08CyclesBound
        blk09CyclesBound blk10CyclesBound blk13CyclesBound blk14CyclesBound detLimbBound hlLimbsAt
        chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_64 node2_63
        w2gCoreHi cfg_w2g_dim512 cycleBound_w2g_dim512
      decide))

def cfg_w2g_dim640 : BkzConfig := ⟨640, 64, 1020, 804⟩
def cycleBound_w2g_dim640 : Nat := 69307953098620739086831370807495591288497256820974329232555944395966001266911
def spaceBound_w2g_dim640 : Nat := 2389100634888

theorem cert_w2g_dim640 :
    RiscvPrefixCertificate 640 (bkzImage cfg_w2g_dim640)
      cycleBound_w2g_dim640 spaceBound_w2g_dim640 59517 1 :=
  w2g_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := by unfold cycleBound_w2g_dim640 MAX_CYCLES; decide)
    (hmult := by decide)
    (hs := mkSpaceOk 640 cfg_w2g_dim640 spaceBound_w2g_dim640 59517 1
      (by decide) (by decide) (by unfold cfg_w2g_dim640 BkzConfig.valid; decide)
      (by decide) (by unfold spaceBound_w2g_dim640 cfg_w2g_dim640; decide)
      (by unfold spaceBound_w2g_dim640; decide))
    (hβ40 := by decide) (hβ64 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch1 := chernoffSpec40Tight) (node2 := node2_64) (node2Tail := node2_63)
    (hch1_le_tail := by unfold chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_63; decide)
    (htail_le_node2 := by unfold node2_63 node2_64; decide)
    (gNum := gNumW2) (gDen := gDenW2)
    (hgPos := fun s h1 h2 => gPosW2 s h1 (h2.trans (by decide)))
    (hExpChk := fun s h1 h2 => expChkW2 s h1 (h2.trans (by decide)))
    (hPrecondFull := fun s h1 h2 => precondChk_64 s h1 h2)
    (hPrecondTail := fun s h1 h2 => precondChk_63 s h1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h2 (by decide))))
    (hpost40 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hpost2 := Or.inl (fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide)))
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRel_hermiteShortVector_ce64_gs (n := 640) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce64_64_le_40 (by decide) 59517 1 target_w2_dim640 basis hdet bOut hprog)
    (hbudget := (w2gTotalCyclesCap_le_upper cfg_w2g_dim640 640 chernoffSpec40Tight.nodeUB node2_64 node2_63).trans (by
      unfold w2gTotalCyclesUpper sumRangeNat stageAStepUpper stageBPosUpper innerResetPhaseUpper
        innerStepUpper trimCheckCap resetFuelMax insertCyclesCap enumCyclesBoundOf enumNodeCycles
        blk03CyclesBound blk04CyclesBound blk07CyclesBound blk07BodyBound blk08CyclesBound
        blk09CyclesBound blk10CyclesBound blk13CyclesBound blk14CyclesBound detLimbBound hlLimbsAt
        chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_64 node2_63
        w2gCoreHi cfg_w2g_dim640 cycleBound_w2g_dim640
      decide))

def cfg_w2g_dim768 : BkzConfig := ⟨768, 64, 1288, 1152⟩
def cycleBound_w2g_dim768 : Nat := 104443808276693503627987997618160457246295203714895858209733496170843096204923
def spaceBound_w2g_dim768 : Nat := 2391530223368

theorem cert_w2g_dim768 :
    RiscvPrefixCertificate 768 (bkzImage cfg_w2g_dim768)
      cycleBound_w2g_dim768 spaceBound_w2g_dim768 599453 1 :=
  w2g_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := by unfold cycleBound_w2g_dim768 MAX_CYCLES; decide)
    (hmult := by decide)
    (hs := mkSpaceOk 768 cfg_w2g_dim768 spaceBound_w2g_dim768 599453 1
      (by decide) (by decide) (by unfold cfg_w2g_dim768 BkzConfig.valid; decide)
      (by decide) (by unfold spaceBound_w2g_dim768 cfg_w2g_dim768; decide)
      (by unfold spaceBound_w2g_dim768; decide))
    (hβ40 := by decide) (hβ64 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch1 := chernoffSpec40Tight) (node2 := node2_64) (node2Tail := node2_63)
    (hch1_le_tail := by unfold chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_63; decide)
    (htail_le_node2 := by unfold node2_63 node2_64; decide)
    (gNum := gNumW2) (gDen := gDenW2)
    (hgPos := fun s h1 h2 => gPosW2 s h1 (h2.trans (by decide)))
    (hExpChk := fun s h1 h2 => expChkW2 s h1 (h2.trans (by decide)))
    (hPrecondFull := fun s h1 h2 => precondChk_64 s h1 h2)
    (hPrecondTail := fun s h1 h2 => precondChk_63 s h1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h2 (by decide))))
    (hpost40 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hpost2 := Or.inl (fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide)))
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRel_hermiteShortVector_ce64_gs (n := 768) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce64_64_le_40 (by decide) 599453 1 target_w2_dim768 basis hdet bOut hprog)
    (hbudget := (w2gTotalCyclesCap_le_upper cfg_w2g_dim768 768 chernoffSpec40Tight.nodeUB node2_64 node2_63).trans (by
      unfold w2gTotalCyclesUpper sumRangeNat stageAStepUpper stageBPosUpper innerResetPhaseUpper
        innerStepUpper trimCheckCap resetFuelMax insertCyclesCap enumCyclesBoundOf enumNodeCycles
        blk03CyclesBound blk04CyclesBound blk07CyclesBound blk07BodyBound blk08CyclesBound
        blk09CyclesBound blk10CyclesBound blk13CyclesBound blk14CyclesBound detLimbBound hlLimbsAt
        chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_64 node2_63
        w2gCoreHi cfg_w2g_dim768 cycleBound_w2g_dim768
      decide))

def cfg_w2g_dim896 : BkzConfig := ⟨896, 63, 1824, 1400⟩
def cycleBound_w2g_dim896 : Nat := 45785161743425821246012417962484829520632887264401721457842134007213629354563
def spaceBound_w2g_dim896 : Nat := 2393433475720

theorem cert_w2g_dim896 :
    RiscvPrefixCertificate 896 (bkzImage cfg_w2g_dim896)
      cycleBound_w2g_dim896 spaceBound_w2g_dim896 5641293 1 :=
  w2g_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := by unfold cycleBound_w2g_dim896 MAX_CYCLES; decide)
    (hmult := by decide)
    (hs := mkSpaceOk 896 cfg_w2g_dim896 spaceBound_w2g_dim896 5641293 1
      (by decide) (by decide) (by unfold cfg_w2g_dim896 BkzConfig.valid; decide)
      (by decide) (by unfold spaceBound_w2g_dim896 cfg_w2g_dim896; decide)
      (by unfold spaceBound_w2g_dim896; decide))
    (hβ40 := by decide) (hβ64 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch1 := chernoffSpec40Tight) (node2 := node2_63) (node2Tail := node2_62)
    (hch1_le_tail := by unfold chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_62; decide)
    (htail_le_node2 := by unfold node2_62 node2_63; decide)
    (gNum := gNumW2) (gDen := gDenW2)
    (hgPos := fun s h1 h2 => gPosW2 s h1 (h2.trans (by decide)))
    (hExpChk := fun s h1 h2 => expChkW2 s h1 (h2.trans (by decide)))
    (hPrecondFull := fun s h1 h2 => precondChk_63 s h1 h2)
    (hPrecondTail := fun s h1 h2 => precondChk_62 s h1 h2)
    (hpost40 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hpost2 := Or.inl (fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide)))
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRel_hermiteShortVector_ce64_gs (n := 896) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce64_63_le_40 (by decide) 5641293 1 target_w2_dim896 basis hdet bOut hprog)
    (hbudget := (w2gTotalCyclesCap_le_upper cfg_w2g_dim896 896 chernoffSpec40Tight.nodeUB node2_63 node2_62).trans (by
      unfold w2gTotalCyclesUpper sumRangeNat stageAStepUpper stageBPosUpper innerResetPhaseUpper
        innerStepUpper trimCheckCap resetFuelMax insertCyclesCap enumCyclesBoundOf enumNodeCycles
        blk03CyclesBound blk04CyclesBound blk07CyclesBound blk07BodyBound blk08CyclesBound
        blk09CyclesBound blk10CyclesBound blk13CyclesBound blk14CyclesBound detLimbBound hlLimbsAt
        chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_63 node2_62
        w2gCoreHi cfg_w2g_dim896 cycleBound_w2g_dim896
      decide))

def cfg_w2g_dim1024 : BkzConfig := ⟨1024, 67, 3300, 2400⟩
def cycleBound_w2g_dim1024 : Nat := 46159968616613355552292085602648534800670373455954655906515546591412634753155
def spaceBound_w2g_dim1024 : Nat := 2398216913352

theorem cert_w2g_dim1024 :
    RiscvPrefixCertificate 1024 (bkzImage cfg_w2g_dim1024)
      cycleBound_w2g_dim1024 spaceBound_w2g_dim1024 26585353 1 :=
  w2g_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := by unfold cycleBound_w2g_dim1024 MAX_CYCLES; decide)
    (hmult := by decide)
    (hs := mkSpaceOk 1024 cfg_w2g_dim1024 spaceBound_w2g_dim1024 26585353 1
      (by decide) (by decide) (by unfold cfg_w2g_dim1024 BkzConfig.valid; decide)
      (by decide) (by unfold spaceBound_w2g_dim1024 cfg_w2g_dim1024; decide)
      (by unfold spaceBound_w2g_dim1024; decide))
    (hβ40 := by decide) (hβ64 := by decide)
    (ht1_lt := by decide) (ht_lt := by decide)
    (ch1 := chernoffSpec40Tight) (node2 := node2_67) (node2Tail := node2_66)
    (hch1_le_tail := by unfold chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_66; decide)
    (htail_le_node2 := by unfold node2_66 node2_67; decide)
    (gNum := gNumW2) (gDen := gDenW2)
    (hgPos := fun s h1 h2 => gPosW2 s h1 (h2.trans (by decide)))
    (hExpChk := fun s h1 h2 => expChkW2 s h1 (h2.trans (by decide)))
    (hPrecondFull := fun s h1 h2 => precondChk_67 s h1 h2)
    (hPrecondTail := fun s h1 h2 => precondChk_66 s h1 (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h2 (by decide))))
    (hpost40 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hpost2 := Or.inr ⟨le_rfl, le_rfl⟩)
    (hQual := fun hk0 hkn basis hdet bOut hprog =>
      progGenBkzRunRel_hermiteShortVector_ce64_gs (n := 1024) (hk := hk0) hkn
        (hβ₁ := by decide) (hβ₂ := by decide) (by decide) (by decide)
        muBeta_ce64_67_le_40 (by decide) 26585353 1 target_w2_dim1024 basis hdet bOut hprog)
    (hbudget := (w2gTotalCyclesCap_le_upper cfg_w2g_dim1024 1024 chernoffSpec40Tight.nodeUB node2_67 node2_66).trans (by
      unfold w2gTotalCyclesUpper sumRangeNat stageAStepUpper stageBPosUpper innerResetPhaseUpper
        innerStepUpper trimCheckCap resetFuelMax insertCyclesCap enumCyclesBoundOf enumNodeCycles
        blk03CyclesBound blk04CyclesBound blk07CyclesBound blk07BodyBound blk08CyclesBound
        blk09CyclesBound blk10CyclesBound blk13CyclesBound blk14CyclesBound detLimbBound hlLimbsAt
        chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num node2_67 node2_66
        w2gCoreHi cfg_w2g_dim1024 cycleBound_w2g_dim1024
      decide))

#print axioms cert_w2g_dim128
#print axioms cert_w2g_dim160
#print axioms cert_w2g_dim192
#print axioms cert_w2g_dim208
#print axioms cert_w2g_dim224
#print axioms cert_w2g_dim256
#print axioms cert_w2g_dim320
#print axioms cert_w2g_dim400
#print axioms cert_w2g_dim512
#print axioms cert_w2g_dim640
#print axioms cert_w2g_dim768
#print axioms cert_w2g_dim896
#print axioms cert_w2g_dim1024

end HermiteSVP.Bkz.W2GlobalTargets
