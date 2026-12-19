import Submission.Bkz.BkzW2Coroutine

/-!
# Wave-2B Milestone-1 Certified Exact-SVP Target Library (`dim-50, 56, 60, 64`)

Certifies 4 exact-SVP Hermite-SVP Pareto records on the `5.94 Gbit` `ref-dim-256-99` engine
using the 2-stage preconditioned `BKZ-40 → Balanced-LLL Trim → Exact SVP` RV64IM coroutine
and odd+even Cohn–Elkies sphere-packing bounds (`d = 2..64`):
- `dim-64`: Exact SVP-64 (`γ = 2.9519 < 3.0`, `W ≈ 2^{229}`, `S ≈ 5.94 Gbit`)
- `dim-60`: Exact SVP-60 (`γ = 2.8717`, `W ≈ 2^{211}`, `S ≈ 5.93 Gbit`)
- `dim-56`: Exact SVP-56 (`γ = 2.7891`, `W ≈ 2^{210}`, `S ≈ 5.92 Gbit`)
- `dim-50`: Exact SVP-50 (`γ = 2.6595`, `W ≈ 2^{209}`, `S ≈ 5.91 Gbit`)

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.W2Targets

open scoped BigOperators
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate HermiteSVP.Lll
open HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution
open HermiteSVP.Bkz.Chernoff
open HermiteSVP.Bkz.W2Blocks HermiteSVP.Bkz.W2Coroutine

/-! ## Section 1: Exact Computable Cycle/Space Caps & Stage-1 Chernoff Spec (`c = 20`, `β₁ = 40`) -/

def w2CoreHi : Nat := 178491029137051244062019

def w2Stage1StepUpper (cfg : BkzConfig) (stage1TreeUB : Nat) : Nat :=
  enumCyclesBoundAt cfg stage1TreeUB + insertOnlyCap cfg + w2CoreHi + 60000

def w2Stage1TourUpper (cfg : BkzConfig) (stage1TreeUB : Nat) : Nat :=
  cfg.maxDim * w2Stage1StepUpper cfg stage1TreeUB + 64

def w2Stage1PrefixUpper (cfg : BkzConfig) (stage1TreeUB : Nat) : Nat :=
  (resetFuelInit + 1) * (cfg.tours * w2Stage1TourUpper cfg stage1TreeUB) + 26000000

def w2TotalCyclesUpper (cfg : BkzConfig) (stage1TreeUB stage2NodeUB : Nat) : Nat :=
  w2CoreHi + 64 +
    (cfg.maxDim - stage1Beta cfg) * w2Stage1PrefixUpper cfg stage1TreeUB +
    w2Stage2Cap cfg stage2NodeUB + 300002

theorem w2TotalCyclesCap_le_upper (cfg : BkzConfig) (stage1TreeUB stage2NodeUB : Nat) :
    w2TotalCyclesCap cfg stage1TreeUB stage2NodeUB ≤
      w2TotalCyclesUpper cfg stage1TreeUB stage2NodeUB := by
  have hcore : CellRiscv64.coreBudget ≤ w2CoreHi :=
    le_trans (Nat.le_add_right _ 300000) CellRiscv64.final_room
  have hstep : w2Stage1StepCap cfg stage1TreeUB ≤ w2Stage1StepUpper cfg stage1TreeUB := by
    unfold w2Stage1StepCap w2Stage1StepUpper; omega
  have htour : w2Stage1TourCap cfg stage1TreeUB ≤ w2Stage1TourUpper cfg stage1TreeUB := by
    unfold w2Stage1TourCap w2Stage1TourUpper
    exact Nat.add_le_add_right (Nat.mul_le_mul_left cfg.maxDim hstep) 64
  have hpref : w2Stage1PrefixCap cfg stage1TreeUB ≤ w2Stage1PrefixUpper cfg stage1TreeUB := by
    unfold w2Stage1PrefixCap w2Stage1PrefixUpper
    exact Nat.add_le_add_right (Nat.mul_le_mul_left (resetFuelInit + 1) (Nat.mul_le_mul_left cfg.tours htour)) 26000000
  have hmul := Nat.mul_le_mul_left (cfg.maxDim - stage1Beta cfg) hpref
  unfold w2TotalCyclesCap w2TotalCyclesUpper
  omega

private theorem mkSpaceOk (maxDim : Nat) (cfg : BkzConfig) (S a b : Nat)
    (h1 : maxDim ≤ 64) (h2 : maxDim ≤ cfg.maxDim) (h3 : cfg.valid)
    (h4 : outputLimbs maxDim a b ≤ 9)
    (h5 : 33 * WORD_BITS + 8 * (21816 + inputBytes maxDim maxDim + outputBytes maxDim maxDim a b) +
          8 * totalScratchBytes cfg + 8 ≤ S)
    (h6 : S < 2 ^ 60) : BkzSpaceOk maxDim cfg S a b :=
  ⟨h1, h2, h3, h4, by unfold fixedSpaceBits; rw [bkzImage_byteSize]; exact h5, h6⟩

private theorem exp_nat_le (k : Nat) (B : Rat)
    (hB : ((27182818286 / 10000000000 : Rat) ^ k) ≤ B) :
    Real.exp (k : ℝ) ≤ (B : ℝ) := by
  have he : Real.exp 1 ≤ ((27182818286 / 10000000000 : Rat) : ℝ) := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hk : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hk]
  have hpow : (Real.exp 1) ^ k ≤ (((27182818286 / 10000000000 : Rat) : ℝ)) ^ k :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he k
  have hBR : (((27182818286 / 10000000000 : Rat) : ℝ)) ^ k ≤ (B : ℝ) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr hB
    simpa only [Rat.cast_pow] using h'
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
      have hmul : ((r (u + 1) : Rat) / 1024) *
          chernoffH (fun k => (r k : Rat) / 1024) (u + 1) ≤
          ((r (u + 1) : Rat) / 1024) * ((chernoffHNatR r (u + 1) : Rat) / 1024) :=
        mul_le_mul_of_nonneg_left ih (by positivity)
      have hdiv : r (u + 1) * chernoffHNatR r (u + 1) ≤
          1024 * ((r (u + 1) * chernoffHNatR r (u + 1) + 1023) / 1024) := by omega
      have hdivQ : ((r (u + 1) * chernoffHNatR r (u + 1) : Nat) : Rat) ≤
          ((1024 * ((r (u + 1) * chernoffHNatR r (u + 1) + 1023) / 1024) : Nat) : Rat) := by
        exact_mod_cast hdiv
      push_cast at hdivQ ⊢
      linarith

private theorem chernoffS_le_natR (r : Nat → Nat) :
    ∀ u, chernoffS (fun k => (r k : Rat) / 1024) (fun k => ((r k - 1024 : Nat) : Rat) / 2048) u ≤
      (chernoffSNatR r u : Rat) / 2048
  | 0 => by simp [chernoffS, chernoffSNatR]
  | u + 1 => by
      unfold chernoffS chernoffSNatR
      have ihS := chernoffS_le_natR r u
      have ihH := chernoffH_le_natR r (u + 1)
      have hmul : (((r (u + 1) - 1024 : Nat) : Rat) / 2048) *
          chernoffH (fun k => (r k : Rat) / 1024) (u + 1) ≤
          (((r (u + 1) - 1024 : Nat) : Rat) / 2048) * ((chernoffHNatR r (u + 1) : Rat) / 1024) :=
        mul_le_mul_of_nonneg_left ihH (by positivity)
      have hdiv : (r (u + 1) - 1024) * chernoffHNatR r (u + 1) ≤
          1024 * (((r (u + 1) - 1024) * chernoffHNatR r (u + 1) + 1023) / 1024) := by omega
      have hdivQ : (((r (u + 1) - 1024) * chernoffHNatR r (u + 1) : Nat) : Rat) ≤
          ((1024 * (((r (u + 1) - 1024) * chernoffHNatR r (u + 1) + 1023) / 1024) : Nat) : Rat) := by
        exact_mod_cast hdiv
      push_cast at hdivQ ⊢
      linarith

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
  · have hQ : ((20 * 10000 * cNat * 37 ^ u : Nat) : Rat) ≤
        ((98696 * 50 ^ u : Nat) : Rat) := by exact_mod_cast hy20
    push_cast at hQ
    have : (20 : Rat) * (cNat : Rat) * 37 ^ u * 10000 ≤ (98696 / 10000 : Rat) * 50 ^ u * 10000 := by
      linarith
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
    push_cast
    linarith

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
    unfold r20TailCheck at hchk
    simp only [h13, ↓reduceIte] at hchk
    rcases of_decide_eq_true hchk with ⟨_, hq1, hq_lt, hsq, hy20⟩
    have hth := theta3_le_nat_tail (cNat := 20) (qNum := r20Num u - 1) (u := u) (by decide) hsq hy20 hq_lt
    rwa [← hq1] at hth

private def fZ20 (u : Nat) : Rat := (r20Num u : Rat) / 1024
private def fP20 (u : Nat) : Rat := ((r20Num u - 1024 : Nat) : Rat) / 2048

private theorem exp20_le : Real.exp ((20 : Rat) : ℝ) ≤ ((485165196 : Rat) : ℝ) := by
  simpa using exp_nat_le 20 485165196 (by norm_num)

/-- Tightened `ChernoffSpec 40` (`nodeUB = 5875997031486518613891176263434495430827129642 ≈ 2^{152.04}`). -/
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
      push_cast at hdivQ
      linarith
    have hR : ((485165196 : Rat) : ℝ) * (chernoffS fZ20 fP20 39 : ℝ) ≤
        (((485165196 * chernoffSNatR r20Num 39 + 2047) / 2048 : Nat) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa only [Rat.cast_mul, Rat.cast_natCast] using h'
    exact hmul.trans hR

/-! ## Section 2: Uniform Stage-1 `htree1` Bound via `chernoffTSR_le_mul_SR` -/

/-- Uniform worst-case `blockLimbAt` bound over all sub-blocks `[j, j + sLen) ⊆ [0, cfg.maxDim)`. -/
def blockLimbMax (cfg : BkzConfig) : Nat :=
  ((∑ i ∈ Finset.Icc 1 cfg.maxDim, detBitExp cfg.maxDim i) + detBitExp cfg.maxDim cfg.maxDim) / 1024 + 1

/-- Uniform worst-case per-node enumeration cycle bound over all sub-blocks of `[0, cfg.maxDim)`. -/
def enumNodeCapMax (cfg : BkzConfig) : Nat :=
  let L := detLimbAt cfg.maxDim cfg.maxDim
  let M := blockLimbMax cfg
  max 6 (max
    (4 + blk07CyclesBoundAt cfg L + blk08CyclesBoundAt L + blk09CyclesBoundAt L M + max 10 (blk10CyclesBoundAt cfg M))
    (max (4 + blk07CyclesBoundAt cfg L + blk08CyclesBoundAt L + blk09CyclesBoundAt L M + 10)
      (max (blk09CyclesBoundAt L M + 16 + blk14CyclesBoundAt L)
        (max (48 + 16 + blk13CyclesBoundAt L + blk09CyclesBoundAt L M + 10)
             (blk09CyclesBoundAt L M + 16 + blk13CyclesBoundAt L)))))

private theorem blockLimbAt_le_max {cfg : BkzConfig} {pos stop : Nat}
    (hmax : cfg.maxDim ≤ 64) (hpos : pos < stop) (hstop : stop ≤ cfg.maxDim) :
    blockLimbAt cfg pos stop ≤ blockLimbMax cfg := by
  unfold blockLimbAt blockLimbMax
  have hsub : Finset.Icc (pos + 1) stop ⊆ Finset.Icc 1 cfg.maxDim := by
    intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  have hsum := Finset.sum_le_sum_of_subset (f := fun i => detBitExp cfg.maxDim i) hsub
  have hpt := detBitExp_mono_j hmax (show pos + 1 ≤ cfg.maxDim by omega) le_rfl
  omega

private theorem enumNodeCapAt_le_max {cfg : BkzConfig} {pos stop : Nat}
    (hmax : cfg.maxDim ≤ 64) (hpos : pos < stop) (hstop : stop ≤ cfg.maxDim) :
    enumNodeCapAt cfg pos stop ≤ enumNodeCapMax cfg := by
  unfold enumNodeCapAt enumNodeCapMax; dsimp only
  have hL : detLimbAt cfg.maxDim stop ≤ detLimbAt cfg.maxDim cfg.maxDim := by
    unfold detLimbAt; have := detBitExp_mono_j hmax hstop le_rfl; omega
  have hM : blockLimbAt cfg pos stop ≤ blockLimbMax cfg := blockLimbAt_le_max hmax hpos hstop
  have h07 : blk07CyclesBoundAt cfg (detLimbAt cfg.maxDim stop) ≤ blk07CyclesBoundAt cfg (detLimbAt cfg.maxDim cfg.maxDim) := by
    unfold blk07CyclesBoundAt blk07BodyBoundAt; gcongr
  have h08 : blk08CyclesBoundAt (detLimbAt cfg.maxDim stop) ≤ blk08CyclesBoundAt (detLimbAt cfg.maxDim cfg.maxDim) := by
    unfold blk08CyclesBoundAt; gcongr
  have h09 : blk09CyclesBoundAt (detLimbAt cfg.maxDim stop) (blockLimbAt cfg pos stop) ≤
      blk09CyclesBoundAt (detLimbAt cfg.maxDim cfg.maxDim) (blockLimbMax cfg) := by
    unfold blk09CyclesBoundAt; gcongr
  have h10 : blk10CyclesBoundAt cfg (blockLimbAt cfg pos stop) ≤ blk10CyclesBoundAt cfg (blockLimbMax cfg) := by
    unfold blk10CyclesBoundAt; gcongr
  have h13 : blk13CyclesBoundAt (detLimbAt cfg.maxDim stop) ≤ blk13CyclesBoundAt (detLimbAt cfg.maxDim cfg.maxDim) := by
    unfold blk13CyclesBoundAt; omega
  have h14 : blk14CyclesBoundAt (detLimbAt cfg.maxDim stop) ≤ blk14CyclesBoundAt (detLimbAt cfg.maxDim cfg.maxDim) := by
    unfold blk14CyclesBoundAt; omega
  omega

private theorem chernoffH_nonneg_local (fZ : Nat → Rat) (hfZ : ∀ u, 0 ≤ fZ u) :
    ∀ u, 0 ≤ chernoffH fZ u
  | 0 => by simp [chernoffH]
  | 1 => by simp [chernoffH]
  | u + 2 => by
      unfold chernoffH
      have ih := chernoffH_nonneg_local fZ hfZ (u + 1)
      have hmul : 0 ≤ fZ (u + 1) * chernoffH fZ (u + 1) := mul_nonneg (hfZ _) ih
      linarith

private theorem chernoffS_mono (fZ fP : Nat → Rat)
    (hfZ : ∀ u, 0 ≤ fZ u) (hfP : ∀ u, 0 ≤ fP u) :
    ∀ {u v : Nat}, u ≤ v → chernoffS fZ fP u ≤ chernoffS fZ fP v
  | u, 0, huv => by rw [Nat.eq_zero_of_le_zero huv]
  | u, v + 1, huv => by
      by_cases heq : u = v + 1
      · subst heq; exact le_rfl
      · have ih := chernoffS_mono fZ fP hfZ hfP (u := u) (v := v) (by omega)
        have hstep : chernoffS fZ fP v ≤ chernoffS fZ fP (v + 1) := by
          change chernoffS fZ fP v ≤ 1 + chernoffS fZ fP v + fP (v + 1) * chernoffH fZ (v + 1)
          have hH := chernoffH_nonneg_local fZ hfZ (v + 1)
          have hmul : 0 ≤ fP (v + 1) * chernoffH fZ (v + 1) := mul_nonneg (hfP _) hH
          linarith
        exact ih.trans hstep

private theorem stage1TreeUB_spec {cfg : BkzConfig} (hmax : cfg.maxDim ≤ 64)
    (ch1 : ChernoffSpec (stage1Beta cfg)) (hβ1 : 2 ≤ stage1Beta cfg)
    (j sLen : Nat) (hjs : j + sLen ≤ cfg.maxDim) (hs2 : 2 ≤ sLen) (hsle : sLen ≤ stage1Beta cfg) :
    Real.exp (ch1.c : ℝ) * (chernoffTS cfg j (j + sLen) ch1.fZ ch1.fP (sLen - 1) : ℝ) ≤
      ((2 * enumNodeCapMax cfg * ch1.nodeUB : Nat) : ℝ) := by
  have hts_eq := (chernoffTSR_of_rat cfg j (j + sLen) ch1.fZ ch1.fP (sLen - 1)).symm
  have hts_le := chernoffTSR_le_mul_SR hmax (pos := j) (stop := j + sLen) (by omega) hjs
    (fZ := fun k => (ch1.fZ k : ℝ)) (fP := fun k => (ch1.fP k : ℝ))
    (fun u => by exact_mod_cast ch1.hfZ_nn u) (fun u => by exact_mod_cast ch1.hfP_nn u)
    (sLen - 1) (by omega)
  rw [hts_eq]
  have hsr_eq := chernoffSR_of_rat ch1.fZ ch1.fP (sLen - 1)
  rw [hsr_eq] at hts_le
  have hs_mono : (chernoffS ch1.fZ ch1.fP (sLen - 1) : ℝ) ≤ (chernoffS ch1.fZ ch1.fP (stage1Beta cfg - 1) : ℝ) := by
    exact_mod_cast chernoffS_mono ch1.fZ ch1.fP ch1.hfZ_nn ch1.hfP_nn (by omega)
  have hcap_le : (enumNodeCapAt cfg j (j + sLen) : ℝ) ≤ (enumNodeCapMax cfg : ℝ) := by
    exact_mod_cast enumNodeCapAt_le_max hmax (by omega) hjs
  have hSnn : (0 : ℝ) ≤ (chernoffS ch1.fZ ch1.fP (sLen - 1) : ℝ) := by
    have h1 := chernoffS_ge_one ch1.fZ ch1.fP ch1.hfZ_nn ch1.hfP_nn (sLen - 1)
    have h1R : (1 : ℝ) ≤ (chernoffS ch1.fZ ch1.fP (sLen - 1) : ℝ) := by exact_mod_cast h1
    linarith
  have hnode := ch1.hnodeUB
  have h1 : Real.exp (ch1.c : ℝ) * (chernoffTSR cfg j (j + sLen) (fun k => (ch1.fZ k : ℝ)) (fun k => (ch1.fP k : ℝ)) (sLen - 1)) ≤
      Real.exp (ch1.c : ℝ) * (2 * (enumNodeCapAt cfg j (j + sLen) : ℝ) * (chernoffS ch1.fZ ch1.fP (sLen - 1) : ℝ)) :=
    mul_le_mul_of_nonneg_left hts_le (Real.exp_pos _).le
  have h2 : 2 * (enumNodeCapAt cfg j (j + sLen) : ℝ) * (chernoffS ch1.fZ ch1.fP (sLen - 1) : ℝ) ≤
      2 * (enumNodeCapMax cfg : ℝ) * (chernoffS ch1.fZ ch1.fP (stage1Beta cfg - 1) : ℝ) := by
    have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap_le (by norm_num : (0 : ℝ) ≤ 2)) hSnn
    have hb := mul_le_mul_of_nonneg_left hs_mono (by positivity : (0 : ℝ) ≤ 2 * (enumNodeCapMax cfg : ℝ))
    exact ha.trans hb
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
  have h4 : Real.exp (ch1.c : ℝ) * (2 * (enumNodeCapMax cfg : ℝ) * (chernoffS ch1.fZ ch1.fP (stage1Beta cfg - 1) : ℝ)) =
      (2 * (enumNodeCapMax cfg : ℝ)) * (Real.exp (ch1.c : ℝ) * (chernoffS ch1.fZ ch1.fP (stage1Beta cfg - 1) : ℝ)) := by ring
  rw [h4] at h3
  have h5 := h3.trans (mul_le_mul_of_nonneg_left hnode (by positivity))
  push_cast
  simpa only [mul_assoc] using h5

/-! ## Section 3: Certified Balanced-LLL Conditioning Ratios (`s = 41..64`, `T₁ = 4`, `β₁ = 40`) -/

def gNumW2 : Nat → Nat
  | 41 => 25273 | 42 => 26147 | 43 => 26996 | 44 => 27827
  | 45 => 28642 | 46 => 29446 | 47 => 30240 | 48 => 31028
  | 49 => 31811 | 50 => 32592 | 51 => 33372 | 52 => 34154
  | 53 => 34939 | 54 => 35729 | 55 => 36526 | 56 => 37331
  | 57 => 38146 | 58 => 38974 | 59 => 39816 | 60 => 40674
  | 61 => 41551 | 62 => 42449 | 63 => 43371 | 64 => 44320
  | _ => 10000

def gDenW2 : Nat → Nat := fun _ => 10000

private theorem gPosW2 (s : Nat) (_h1 : 40 < s) (_h2 : s ≤ 64) : 0 < gNumW2 s ∧ 0 < gDenW2 s := by
  have hall : (List.range 65).all (fun i => if 40 < i then decide (0 < gNumW2 i ∧ 0 < gDenW2 i) else true) = true := by decide
  have h := List.all_eq_true.mp hall s (List.mem_range.mpr (by omega))
  simp only [_h1, ↓reduceIte] at h
  exact of_decide_eq_true h

private theorem expChkW2_all :
    (List.range 65).all (fun s =>
      if 40 < s then expHalfFixedCheck ((gsIterList s 40 2525888 lnGbCENat64 4).getD 1 0) (gNumW2 s) (gDenW2 s)
      else true) = true := by decide

private theorem expChkW2 {maxDim : Nat} (hmax : maxDim ≤ 64) (s : Nat) (h1 : 40 < s) (h2 : s ≤ maxDim) :
    expHalfFixedCheck ((gsIterList s 40 2525888 lnGbCENat64 4).getD 1 0) (gNumW2 s) (gDenW2 s) = true := by
  have h := List.all_eq_true.mp expChkW2_all s (List.mem_range.mpr (by omega))
  simpa only [h1, ↓reduceIte] using h

private theorem precondChk_of_all {maxDim stage2NodeUB : Nat}
    (hall : (List.range (maxDim + 1)).all (fun s =>
      if 40 < s then precondCheck8Nat s (gNumW2 s) (gDenW2 s) stage2NodeUB else true) = true)
    (s : Nat) (h1 : 40 < s) (h2 : s ≤ maxDim) :
    precondCheck8Nat s (gNumW2 s) (gDenW2 s) stage2NodeUB = true := by
  have h := List.all_eq_true.mp hall s (List.mem_range.mpr (by omega))
  simpa only [h1, ↓reduceIte] using h

/-! ## Section 4: Milestone-1 Exact-SVP Targets (`dim-64`, `dim-60`, `dim-56`, `dim-50`) -/

def cfg_w2_dim64 : BkzConfig := ⟨64, 64, 4⟩
def cfg_w2_dim60 : BkzConfig := ⟨60, 60, 4⟩
def cfg_w2_dim56 : BkzConfig := ⟨56, 56, 4⟩
def cfg_w2_dim50 : BkzConfig := ⟨50, 50, 4⟩

def stage2NodeUB_w2_dim64 : Nat := 4144134804390175960796851702132437691475627662405713109841167
def stage2NodeUB_w2_dim60 : Nat := 3125396112477386865462113337195549870191540227798454497
def stage2NodeUB_w2_dim56 : Nat := 503110836863869606359897164601493352023514484692
def stage2NodeUB_w2_dim50 : Nat := chernoffSpec40Tight.nodeUB

def stage1TreeUB_w2 (cfg : BkzConfig) : Nat := 2 * enumNodeCapMax cfg * chernoffSpec40Tight.nodeUB

def cycleBound_w2_dim64 : Nat := 182011218583419911792568870476231161745888679213762786975681100594621
def cycleBound_w2_dim60 : Nat := 439618064923694837896511580579044468060786001383504872140454053
def cycleBound_w2_dim56 : Nat := 199452118939956196586220335394902692237263791073999744540816513
def cycleBound_w2_dim50 : Nat := 80809615020063793907397903532107622419413249442025639403893667

def spaceBound_w2_dim64 : Nat := 5939962568
def spaceBound_w2_dim60 : Nat := 5925940040
def spaceBound_w2_dim56 : Nat := 5913579976
def spaceBound_w2_dim50 : Nat := 5898079944

/-- **Milestone-1 Flagship Certificate (`dim-64`)**: Exact SVP-64, `γ = 2.95191 < 3.0`, `S = 5.93996 Gbit`. -/
theorem cert_w2_svp_dim64 :
    RiscvPrefixCertificate 64 (bkzImage cfg_w2_dim64)
      cycleBound_w2_dim64 spaceBound_w2_dim64 295191 100000 :=
  w2_svp_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := by unfold cycleBound_w2_dim64 MAX_CYCLES; decide)
    (hmult := by decide)
    (hs := mkSpaceOk 64 cfg_w2_dim64 spaceBound_w2_dim64 295191 100000
      (by decide) (by decide) (by unfold cfg_w2_dim64 BkzConfig.valid; decide)
      (by decide) (by unfold spaceBound_w2_dim64 cfg_w2_dim64; decide)
      (by unfold spaceBound_w2_dim64; decide))
    (hmax_le_beta := by decide)
    (hβ1_2 := by decide) (htours1 := by decide) (htours_lt := by decide)
    (hce := by norm_num [gammaBarRatCE64, gammaBarCENum64])
    (ch1 := chernoffSpec40Tight)
    (stage1TreeUB := stage1TreeUB_w2 cfg_w2_dim64)
    (stage2NodeUB := stage2NodeUB_w2_dim64)
    (hch1_le := by unfold chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num stage2NodeUB_w2_dim64; decide)
    (htree1 := fun j sLen hjs hs2 hsle => stage1TreeUB_spec (cfg := cfg_w2_dim64) (by decide) chernoffSpec40Tight (by decide) j sLen hjs hs2 hsle)
    (gNum := gNumW2) (gDen := gDenW2)
    (hgPos := fun s h1 h2 => gPosW2 s h1 h2)
    (hExpChk := fun s h1 h2 => expChkW2 (by decide) s h1 h2)
    (hPrecondChk := precondChk_of_all (by decide))
    (hpost1 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hpost2 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hbudget := (w2TotalCyclesCap_le_upper cfg_w2_dim64 (stage1TreeUB_w2 cfg_w2_dim64) stage2NodeUB_w2_dim64).trans (by
      unfold w2TotalCyclesUpper w2Stage1PrefixUpper w2Stage1TourUpper w2Stage1StepUpper
        w2Stage2Cap stage1TreeUB_w2 enumNodeCapMax blockLimbMax enumNodeCapAt
        enumCyclesBoundAt insertOnlyCap blk03CyclesBound blk04CyclesBound detLimbBound
        blk07CyclesBoundAt blk07BodyBoundAt blk08CyclesBoundAt blk09CyclesBoundAt
        blk10CyclesBoundAt blk13CyclesBoundAt blk14CyclesBoundAt detLimbAt blockLimbAt detBitExp
        chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num stage2NodeUB_w2_dim64
        w2CoreHi resetFuelInit stage1Beta cfg_w2_dim64 cycleBound_w2_dim64
      decide))

/-- **Milestone-1 Certificate (`dim-60`)**: Exact SVP-60, `γ = 2.8717`, `S = 5.92594 Gbit`. -/
theorem cert_w2_svp_dim60 :
    RiscvPrefixCertificate 60 (bkzImage cfg_w2_dim60)
      cycleBound_w2_dim60 spaceBound_w2_dim60 28717 10000 :=
  w2_svp_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := by unfold cycleBound_w2_dim60 MAX_CYCLES; decide)
    (hmult := by decide)
    (hs := mkSpaceOk 60 cfg_w2_dim60 spaceBound_w2_dim60 28717 10000
      (by decide) (by decide) (by unfold cfg_w2_dim60 BkzConfig.valid; decide)
      (by decide) (by unfold spaceBound_w2_dim60 cfg_w2_dim60; decide)
      (by unfold spaceBound_w2_dim60; decide))
    (hmax_le_beta := by decide)
    (hβ1_2 := by decide) (htours1 := by decide) (htours_lt := by decide)
    (hce := by norm_num [gammaBarRatCE64, gammaBarCENum64])
    (ch1 := chernoffSpec40Tight)
    (stage1TreeUB := stage1TreeUB_w2 cfg_w2_dim60)
    (stage2NodeUB := stage2NodeUB_w2_dim60)
    (hch1_le := by unfold chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num stage2NodeUB_w2_dim60; decide)
    (htree1 := fun j sLen hjs hs2 hsle => stage1TreeUB_spec (cfg := cfg_w2_dim60) (by decide) chernoffSpec40Tight (by decide) j sLen hjs hs2 hsle)
    (gNum := gNumW2) (gDen := gDenW2)
    (hgPos := fun s h1 h2 => gPosW2 s h1 (by omega))
    (hExpChk := fun s h1 h2 => expChkW2 (by decide) s h1 h2)
    (hPrecondChk := precondChk_of_all (by decide))
    (hpost1 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hpost2 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hbudget := (w2TotalCyclesCap_le_upper cfg_w2_dim60 (stage1TreeUB_w2 cfg_w2_dim60) stage2NodeUB_w2_dim60).trans (by
      unfold w2TotalCyclesUpper w2Stage1PrefixUpper w2Stage1TourUpper w2Stage1StepUpper
        w2Stage2Cap stage1TreeUB_w2 enumNodeCapMax blockLimbMax enumNodeCapAt
        enumCyclesBoundAt insertOnlyCap blk03CyclesBound blk04CyclesBound detLimbBound
        blk07CyclesBoundAt blk07BodyBoundAt blk08CyclesBoundAt blk09CyclesBoundAt
        blk10CyclesBoundAt blk13CyclesBoundAt blk14CyclesBoundAt detLimbAt blockLimbAt detBitExp
        chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num stage2NodeUB_w2_dim60
        w2CoreHi resetFuelInit stage1Beta cfg_w2_dim60 cycleBound_w2_dim60
      decide))

/-- **Milestone-1 Certificate (`dim-56`)**: Exact SVP-56, `γ = 2.7891`, `S = 5.91358 Gbit`. -/
theorem cert_w2_svp_dim56 :
    RiscvPrefixCertificate 56 (bkzImage cfg_w2_dim56)
      cycleBound_w2_dim56 spaceBound_w2_dim56 27891 10000 :=
  w2_svp_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := by unfold cycleBound_w2_dim56 MAX_CYCLES; decide)
    (hmult := by decide)
    (hs := mkSpaceOk 56 cfg_w2_dim56 spaceBound_w2_dim56 27891 10000
      (by decide) (by decide) (by unfold cfg_w2_dim56 BkzConfig.valid; decide)
      (by decide) (by unfold spaceBound_w2_dim56 cfg_w2_dim56; decide)
      (by unfold spaceBound_w2_dim56; decide))
    (hmax_le_beta := by decide)
    (hβ1_2 := by decide) (htours1 := by decide) (htours_lt := by decide)
    (hce := by norm_num [gammaBarRatCE64, gammaBarCENum64])
    (ch1 := chernoffSpec40Tight)
    (stage1TreeUB := stage1TreeUB_w2 cfg_w2_dim56)
    (stage2NodeUB := stage2NodeUB_w2_dim56)
    (hch1_le := by unfold chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num stage2NodeUB_w2_dim56; decide)
    (htree1 := fun j sLen hjs hs2 hsle => stage1TreeUB_spec (cfg := cfg_w2_dim56) (by decide) chernoffSpec40Tight (by decide) j sLen hjs hs2 hsle)
    (gNum := gNumW2) (gDen := gDenW2)
    (hgPos := fun s h1 h2 => gPosW2 s h1 (by omega))
    (hExpChk := fun s h1 h2 => expChkW2 (by decide) s h1 h2)
    (hPrecondChk := precondChk_of_all (by decide))
    (hpost1 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hpost2 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hbudget := (w2TotalCyclesCap_le_upper cfg_w2_dim56 (stage1TreeUB_w2 cfg_w2_dim56) stage2NodeUB_w2_dim56).trans (by
      unfold w2TotalCyclesUpper w2Stage1PrefixUpper w2Stage1TourUpper w2Stage1StepUpper
        w2Stage2Cap stage1TreeUB_w2 enumNodeCapMax blockLimbMax enumNodeCapAt
        enumCyclesBoundAt insertOnlyCap blk03CyclesBound blk04CyclesBound detLimbBound
        blk07CyclesBoundAt blk07BodyBoundAt blk08CyclesBoundAt blk09CyclesBoundAt
        blk10CyclesBoundAt blk13CyclesBoundAt blk14CyclesBoundAt detLimbAt blockLimbAt detBitExp
        chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num stage2NodeUB_w2_dim56
        w2CoreHi resetFuelInit stage1Beta cfg_w2_dim56 cycleBound_w2_dim56
      decide))

/-- **Milestone-1 Certificate (`dim-50`)**: Exact SVP-50, `γ = 2.6595`, `S = 5.89808 Gbit`. -/
theorem cert_w2_svp_dim50 :
    RiscvPrefixCertificate 50 (bkzImage cfg_w2_dim50)
      cycleBound_w2_dim50 spaceBound_w2_dim50 26595 10000 :=
  w2_svp_prefix_certificate
    (hdim := by unfold SupportedDimension; decide)
    (hcyc := by unfold cycleBound_w2_dim50 MAX_CYCLES; decide)
    (hmult := by decide)
    (hs := mkSpaceOk 50 cfg_w2_dim50 spaceBound_w2_dim50 26595 10000
      (by decide) (by decide) (by unfold cfg_w2_dim50 BkzConfig.valid; decide)
      (by decide) (by unfold spaceBound_w2_dim50 cfg_w2_dim50; decide)
      (by unfold spaceBound_w2_dim50; decide))
    (hmax_le_beta := by decide)
    (hβ1_2 := by decide) (htours1 := by decide) (htours_lt := by decide)
    (hce := by norm_num [gammaBarRatCE64, gammaBarCENum64])
    (ch1 := chernoffSpec40Tight)
    (stage1TreeUB := stage1TreeUB_w2 cfg_w2_dim50)
    (stage2NodeUB := stage2NodeUB_w2_dim50)
    (hch1_le := le_rfl)
    (htree1 := fun j sLen hjs hs2 hsle => stage1TreeUB_spec (cfg := cfg_w2_dim50) (by decide) chernoffSpec40Tight (by decide) j sLen hjs hs2 hsle)
    (gNum := gNumW2) (gDen := gDenW2)
    (hgPos := fun s h1 h2 => gPosW2 s h1 (by omega))
    (hExpChk := fun s h1 h2 => expChkW2 (by decide) s h1 h2)
    (hPrecondChk := precondChk_of_all (by decide))
    (hpost1 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hpost2 := fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj (by decide))
    (hbudget := (w2TotalCyclesCap_le_upper cfg_w2_dim50 (stage1TreeUB_w2 cfg_w2_dim50) stage2NodeUB_w2_dim50).trans (by
      unfold w2TotalCyclesUpper w2Stage1PrefixUpper w2Stage1TourUpper w2Stage1StepUpper
        w2Stage2Cap stage1TreeUB_w2 enumNodeCapMax blockLimbMax enumNodeCapAt
        enumCyclesBoundAt insertOnlyCap blk03CyclesBound blk04CyclesBound detLimbBound
        blk07CyclesBoundAt blk07BodyBoundAt blk08CyclesBoundAt blk09CyclesBoundAt
        blk10CyclesBoundAt blk13CyclesBoundAt blk14CyclesBoundAt detLimbAt blockLimbAt detBitExp
        chernoffSpec40Tight chernoffSNatR chernoffHNatR r20Num stage2NodeUB_w2_dim50
        w2CoreHi resetFuelInit stage1Beta cfg_w2_dim50 cycleBound_w2_dim50
      decide))

#print axioms cert_w2_svp_dim64
#print axioms cert_w2_svp_dim60
#print axioms cert_w2_svp_dim56
#print axioms cert_w2_svp_dim50

end HermiteSVP.Bkz.W2Targets
