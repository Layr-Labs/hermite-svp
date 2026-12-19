import Submission.Bkz.BkzCoroutineExecution
import Submission.BkzMath.BkzCECerts

/-!
# Parametric Target Library for `dim-64..100` (`5.9 Gb`, `entryBits = 80`, native `δ = 99/100`)

Instantiates `RiscvPrefixCertificate` for `dim-64` (`BKZ-24/32/36`), `dim-72` (`BKZ-32`),
`dim-80` (`BKZ-28`), `dim-88` (`BKZ-22`), `dim-96` (`BKZ-18`), and `dim-100` (`BKZ-16`)
on the `5.9 Gb` (`< 2^80`, `maxDim ≤ 256`) engine upgraded with:
- Geometric-series L1 post-insertion check (`postInsertBoundCheck99Geom ... (2^80)`),
- Gauss–Seidel exact convergence (`bkzHermiteBoundGS`),
- Poisson-summation `θ₃` Chernoff–Gaussian enumeration bounds (`c = 9, 13, 20`),
- Self-contained Cohn–Elkies integer-SOS Hermite bounds (`d ≤ 48`, `BkzCECerts.lean`).
Strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace HermiteSVP.Bkz.Targets

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate HermiteSVP.Lll
open HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution
open HermiteSVP.Bkz.CoroutineExecution HermiteSVP.Bkz.Chernoff

/-! ## Section 1: Closed-Form Cycle/Space Helpers & Fast Pure-`Nat` `θ₃` Chernoff Builder -/

def exactCyclesUpper (cfg : BkzConfig) (nodeUB : Nat) : Nat :=
  let coreHi := 178491029137051244062019
  let enumB := blk03CyclesBound cfg + blk04CyclesBound cfg + 3 * enumNodeCycles cfg * nodeUB + 64
  let posStep := enumB + insertCyclesCap cfg + coreHi + 64
  let tourB := (cfg.maxDim - 1) * posStep + 20
  coreHi + 36 + cfg.tours * tourB + 300002

theorem bkzTotalCyclesCapOf_le_exact (cfg : BkzConfig) (nodeUB : Nat) :
    bkzTotalCyclesCapOf cfg nodeUB ≤ exactCyclesUpper cfg nodeUB := by
  have hcore : CellRiscv64.coreBudget ≤ 178491029137051244062019 :=
    le_trans (Nat.le_add_right _ 300000) CellRiscv64.final_room
  unfold bkzTotalCyclesCapOf tourCapOf posStepCapOf enumCyclesBoundOf exactCyclesUpper
  dsimp only
  generalize CellRiscv64.coreBudget = cb at hcore ⊢
  have h1 :
      blk03CyclesBound cfg + blk04CyclesBound cfg +
        3 * enumNodeCycles cfg * nodeUB + 64 +
        insertCyclesCap cfg + cb + 64 ≤
      blk03CyclesBound cfg + blk04CyclesBound cfg +
        3 * enumNodeCycles cfg * nodeUB + 64 +
        insertCyclesCap cfg + 178491029137051244062019 + 64 := by
    omega
  have h2 := Nat.mul_le_mul_left (cfg.maxDim - 1) h1
  have h3 := Nat.mul_le_mul_left cfg.tours (Nat.add_le_add_right h2 20)
  omega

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
        1024 * ((r (u + 1) * chernoffHNatR r (u + 1) + 1023) / 1024) := by
      omega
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
        1024 * (((r (u + 1) - 1024) * chernoffHNatR r (u + 1) + 1023) / 1024) := by
      omega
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

private theorem mkSpaceOk (maxDim : Nat) (cfg : BkzConfig) (S a b : Nat)
    (h1 : maxDim ≤ 256) (h2 : maxDim ≤ cfg.maxDim) (h3 : cfg.valid)
    (h4 : outputLimbs maxDim a b ≤ 9)
    (h5 : 33 * WORD_BITS + 8 * (20560 + inputBytes maxDim maxDim + outputBytes maxDim maxDim a b) +
          8 * totalScratchBytes cfg + 8 ≤ S)
    (h6 : S < 2 ^ 60) : BkzSpaceOk maxDim cfg S a b :=
  ⟨h1, h2, h3, h4, by unfold fixedSpaceBits; rw [bkzImage_byteSize]; exact h5, h6⟩

private theorem mkTargetCertCEGS {maxDim cycleBound spaceBound gammaNum gammaDen : Nat}
    {cfg : BkzConfig} (ch : ChernoffSpec cfg.beta)
    (hdim : SupportedDimension maxDim)
    (hcyc : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES)
    (hmult : 0 < gammaNum ∧ 0 < gammaDen)
    (hs : BkzSpaceOk maxDim cfg spaceBound gammaNum gammaDen)
    (hβ2 : 2 ≤ cfg.beta) (hβ36 : cfg.beta ≤ 36)
    (htours1 : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    (hW : exactCyclesUpper cfg ch.nodeUB ≤ cycleBound)
    (hgamma : ∀ j, 1 ≤ j → j ≤ maxDim →
      bkzHermiteBoundGS gammaBarRatCE (99 / 100) j cfg.beta cfg.tours ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (hpost : postInsertBoundCheck99Geom maxDim maxDim cfg.beta (2 ^ 80) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate_gen hdim hcyc hmult hs ch hβ2 hβ36 htours1 htours_lt
    ((bkzTotalCyclesCapOf_le_exact cfg ch.nodeUB).trans hW)
    (fun _hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_ce_gs hkn (by omega) htours1 gammaNum gammaDen hgamma bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj hpost)

/-! ## Section 2: Shared Poisson-`θ₃` Chernoff–Gaussian Tables (`c = 9, 13, 20`) -/

private def r9Num : Nat → Nat
  | 0 => 1025 | 1 => 1027 | 2 => 1040 | 3 => 1081 | 4 => 1174 | 5 => 1369 | 6 => 1501 | 7 => 1737
  | 8 => 2019 | 9 => 2347 | 10 => 2728 | 11 => 3171 | 12 => 3686 | 13 => 4284 | 14 => 4980
  | 15 => 5789 | 16 => 6730 | 17 => 7823 | 18 => 9094 | 19 => 10571 | 20 => 12288 | 21 => 14285
  | 22 => 16605 | 23 => 19303 | _ => 1024

private def r9TailCheck (u : Nat) : Bool :=
  if u < 10 then true
  else
    let q := r9Num u - 1
    decide (1024 ≤ r9Num u ∧ r9Num u = q + 1 ∧ q ≤ 10000000 ∧
      3141593 * 1048576 * 50 ^ u ≤ 1000000 * 9 * q ^ 2 * 37 ^ u ∧
      20 * 10000 * 9 * 37 ^ u ≤ 98696 * 50 ^ u)

private theorem r9TailCheck_all : (List.range 24).all r9TailCheck = true := by decide

private theorem r9_ge_1024 (u : Nat) : 1024 ≤ r9Num u := by
  by_cases h : u < 24
  · have : (List.range 24).all (fun k => decide (1024 ≤ r9Num k)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this u (List.mem_range.mpr h))
  · have : r9Num u = 1024 := by
      unfold r9Num
      split <;> first | omega | rfl
    omega

private theorem r9_spec (u : Nat) (hu : u < 24) :
    theta3 (((9 : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((r9Num u : Rat) / 1024 : Rat) : ℝ) := by
  by_cases h10 : u < 10
  · interval_cases u
    · exact theta3_le_rat_large (c := 9) (aLo := 9) (r := 1025 / 1024) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 9) (aLo := 53 / 8) (r := 1027 / 1024) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 9) (aLo := 39 / 8) (r := 1040 / 1024) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 9) (aLo := 29 / 8) (r := 1081 / 1024) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 9) (aLo := 43 / 16) (r := 1174 / 1024) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 9) (aLo := 31 / 16) (r := 1369 / 1024) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 9) (yLo := 6) (q := 1493 / 1024) (r := 1501 / 1024) (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 9) (yLo := 9) (q := 1736 / 1024) (r := 1737 / 1024) (by norm_num) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 9) (yLo := 12) (q := 2018 / 1024) (r := 2019 / 1024) (by norm_num) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 9) (yLo := 16) (q := 2346 / 1024) (r := 2347 / 1024) (by norm_num) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num) (by norm_num)
  · have hchk := List.all_eq_true.mp r9TailCheck_all u (List.mem_range.mpr hu)
    unfold r9TailCheck at hchk
    simp only [h10, ↓reduceIte] at hchk
    rcases of_decide_eq_true hchk with ⟨_, hq1, hq_lt, hsq, hy20⟩
    have hth := theta3_le_nat_tail (cNat := 9) (qNum := r9Num u - 1) (u := u) (by decide) hsq hy20 hq_lt
    rwa [← hq1] at hth

private def fZ9 (u : Nat) : Rat := (r9Num u : Rat) / 1024
private def fP9 (u : Nat) : Rat := ((r9Num u - 1024 : Nat) : Rat) / 2048

private theorem exp9_le : Real.exp ((9 : Rat) : ℝ) ≤ ((8104 : Rat) : ℝ) := by
  simpa using exp_nat_le 9 8104 (by norm_num)

private def mkChernoffSpec9 (beta : Nat) (hβ24 : beta ≤ 24) (ub : Nat)
    (hNat : 8104 * chernoffSNatR r9Num (beta - 1) ≤ 2048 * ub) :
    ChernoffSpec beta where
  c := 9
  hc_pos := by decide
  fZ := fZ9
  fP := fP9
  hfZ_nn := fun u => by unfold fZ9; positivity
  hfP_nn := fun u => by unfold fP9; positivity
  hfZ := fun u hu => r9_spec u (by omega)
  hfP := fun u hu => by
    have h := r9_spec u (by omega)
    have hge := r9_ge_1024 u
    have hsub : ((r9Num u - 1024 : Nat) : ℝ) = (r9Num u : ℝ) - 1024 := by
      simpa using (Nat.cast_sub hge : ((r9Num u - 1024 : Nat) : ℝ) = (r9Num u : ℝ) - (1024 : Nat))
    unfold fP9
    push_cast at h ⊢
    rw [hsub]
    linarith
  nodeUB := ub
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ9 fP9 (beta - 1) : ℝ) := by
      have h1 := chernoffS_ge_one fZ9 fP9 (fun u => by unfold fZ9; positivity)
        (fun u => by unfold fP9; positivity) (beta - 1)
      have h1R : (1 : ℝ) ≤ (chernoffS fZ9 fP9 (beta - 1) : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.exp ((9 : Rat) : ℝ) * (chernoffS fZ9 fP9 (beta - 1) : ℝ) ≤
        ((8104 : Rat) : ℝ) * (chernoffS fZ9 fP9 (beta - 1) : ℝ) :=
      mul_le_mul_of_nonneg_right exp9_le hSnn
    have hS : chernoffS fZ9 fP9 (beta - 1) ≤ (chernoffSNatR r9Num (beta - 1) : Rat) / 2048 :=
      chernoffS_le_natR r9Num (beta - 1)
    have hNatQ : ((8104 * chernoffSNatR r9Num (beta - 1) : Nat) : Rat) ≤
        ((2048 * ub : Nat) : Rat) := by exact_mod_cast hNat
    push_cast at hNatQ
    have hQ : (8104 : Rat) * chernoffS fZ9 fP9 (beta - 1) ≤ (ub : Rat) := by linarith
    have hR : ((8104 : Rat) : ℝ) * (chernoffS fZ9 fP9 (beta - 1) : ℝ) ≤ (ub : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa only [Rat.cast_mul, Rat.cast_natCast] using h'
    exact hmul.trans hR

private def r13Num : Nat → Nat
  | 0 => 1025 | 1 => 1025 | 2 => 1026 | 3 => 1035 | 4 => 1068 | 5 => 1147 | 6 => 1302 | 7 => 1568
  | 8 => 2009 | 9 => 1953 | 10 => 2270 | 11 => 2639 | 12 => 3067 | 13 => 3565 | 14 => 4144
  | 15 => 4817 | 16 => 5600 | 17 => 6509 | 18 => 7567 | 19 => 8796 | 20 => 10225 | 21 => 11886
  | 22 => 13817 | 23 => 16061 | 24 => 18671 | 25 => 21704 | 26 => 25230 | 27 => 29329
  | 28 => 34094 | 29 => 39633 | 30 => 46072 | 31 => 53558 | _ => 1024

private def r13TailCheck (u : Nat) : Bool :=
  if u < 11 then true
  else
    let q := r13Num u - 1
    decide (1024 ≤ r13Num u ∧ r13Num u = q + 1 ∧ q ≤ 10000000 ∧
      3141593 * 1048576 * 50 ^ u ≤ 1000000 * 13 * q ^ 2 * 37 ^ u ∧
      20 * 10000 * 13 * 37 ^ u ≤ 98696 * 50 ^ u)

private theorem r13TailCheck_all : (List.range 32).all r13TailCheck = true := by decide

private theorem r13_ge_1024 (u : Nat) : 1024 ≤ r13Num u := by
  by_cases h : u < 32
  · have : (List.range 32).all (fun k => decide (1024 ≤ r13Num k)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this u (List.mem_range.mpr h))
  · have : r13Num u = 1024 := by
      unfold r13Num
      split <;> first | omega | rfl
    omega

private theorem r13_spec (u : Nat) (hu : u < 32) :
    theta3 (((13 : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((r13Num u : Rat) / 1024 : Rat) : ℝ) := by
  by_cases h11 : u < 11
  · interval_cases u
    · exact theta3_le_rat_large (c := 13) (aLo := 208 / 16) (r := 1025 / 1024) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 153 / 16) (r := 1025 / 1024) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 113 / 16) (r := 1026 / 1024) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 84 / 16) (r := 1035 / 1024) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 62 / 16) (r := 1068 / 1024) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 46 / 16) (r := 1147 / 1024) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 34 / 16) (r := 1302 / 1024) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 25 / 16) (r := 1568 / 1024) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 18 / 16) (r := 2009 / 1024) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 13) (yLo := 11) (q := 1952 / 1024) (r := 1953 / 1024) (by norm_num) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 13) (yLo := 15) (q := 2269 / 1024) (r := 2270 / 1024) (by norm_num) (by norm_num) (by norm_num) 10 (by norm_num) (by norm_num) (by norm_num)
  · have hchk := List.all_eq_true.mp r13TailCheck_all u (List.mem_range.mpr hu)
    unfold r13TailCheck at hchk
    simp only [h11, ↓reduceIte] at hchk
    rcases of_decide_eq_true hchk with ⟨_, hq1, hq_lt, hsq, hy20⟩
    have hth := theta3_le_nat_tail (cNat := 13) (qNum := r13Num u - 1) (u := u) (by decide) hsq hy20 hq_lt
    rwa [← hq1] at hth

private def fZ13 (u : Nat) : Rat := (r13Num u : Rat) / 1024
private def fP13 (u : Nat) : Rat := ((r13Num u - 1024 : Nat) : Rat) / 2048

private theorem exp13_le : Real.exp ((13 : Rat) : ℝ) ≤ ((442414 : Rat) : ℝ) := by
  simpa using exp_nat_le 13 442414 (by norm_num)

private def mkChernoffSpec13 (beta : Nat) (hβ32 : beta ≤ 32) (ub : Nat)
    (hNat : 442414 * chernoffSNatR r13Num (beta - 1) ≤ 2048 * ub) :
    ChernoffSpec beta where
  c := 13
  hc_pos := by decide
  fZ := fZ13
  fP := fP13
  hfZ_nn := fun u => by unfold fZ13; positivity
  hfP_nn := fun u => by unfold fP13; positivity
  hfZ := fun u hu => r13_spec u (by omega)
  hfP := fun u hu => by
    have h := r13_spec u (by omega)
    have hge := r13_ge_1024 u
    have hsub : ((r13Num u - 1024 : Nat) : ℝ) = (r13Num u : ℝ) - 1024 := by
      simpa using (Nat.cast_sub hge : ((r13Num u - 1024 : Nat) : ℝ) = (r13Num u : ℝ) - (1024 : Nat))
    unfold fP13
    push_cast at h ⊢
    rw [hsub]
    linarith
  nodeUB := ub
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ13 fP13 (beta - 1) : ℝ) := by
      have h1 := chernoffS_ge_one fZ13 fP13 (fun u => by unfold fZ13; positivity)
        (fun u => by unfold fP13; positivity) (beta - 1)
      have h1R : (1 : ℝ) ≤ (chernoffS fZ13 fP13 (beta - 1) : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.exp ((13 : Rat) : ℝ) * (chernoffS fZ13 fP13 (beta - 1) : ℝ) ≤
        ((442414 : Rat) : ℝ) * (chernoffS fZ13 fP13 (beta - 1) : ℝ) :=
      mul_le_mul_of_nonneg_right exp13_le hSnn
    have hS : chernoffS fZ13 fP13 (beta - 1) ≤ (chernoffSNatR r13Num (beta - 1) : Rat) / 2048 :=
      chernoffS_le_natR r13Num (beta - 1)
    have hNatQ : ((442414 * chernoffSNatR r13Num (beta - 1) : Nat) : Rat) ≤
        ((2048 * ub : Nat) : Rat) := by exact_mod_cast hNat
    push_cast at hNatQ
    have hQ : (442414 : Rat) * chernoffS fZ13 fP13 (beta - 1) ≤ (ub : Rat) := by linarith
    have hR : ((442414 : Rat) : ℝ) * (chernoffS fZ13 fP13 (beta - 1) : ℝ) ≤ (ub : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa only [Rat.cast_mul, Rat.cast_natCast] using h'
    exact hmul.trans hR

private def r20Num : Nat → Nat
  | 0 => 1025 | 1 => 1025 | 2 => 1025 | 3 => 1025 | 4 => 1030 | 5 => 1049 | 6 => 1107 | 7 => 1235
  | 8 => 1455 | 9 => 1577 | 10 => 1830 | 11 => 2128 | 12 => 2473 | 13 => 2875 | 14 => 3341 | 15 => 3884
  | 16 => 4515 | 17 => 5248 | 18 => 6101 | 19 => 7092 | 20 => 8244 | 21 => 9583 | 22 => 11140 | 23 => 12949
  | 24 => 15053 | 25 => 17498 | 26 => 20341 | 27 => 23646 | 28 => 27488 | 29 => 31954 | 30 => 37145 | 31 => 43180
  | 32 => 50196 | 33 => 58351 | 34 => 67831 | 35 => 78852 | 36 => 91663 | _ => 1024

private def r20TailCheck (u : Nat) : Bool :=
  if u < 13 then true
  else
    let q := r20Num u - 1
    decide (1024 ≤ r20Num u ∧ r20Num u = q + 1 ∧ q ≤ 10000000 ∧
      3141593 * 1048576 * 50 ^ u ≤ 1000000 * 20 * q ^ 2 * 37 ^ u ∧
      20 * 10000 * 20 * 37 ^ u ≤ 98696 * 50 ^ u)

private theorem r20TailCheck_all : (List.range 37).all r20TailCheck = true := by decide

private theorem r20_ge_1024 (u : Nat) : 1024 ≤ r20Num u := by
  by_cases h : u < 37
  · have : (List.range 37).all (fun k => decide (1024 ≤ r20Num k)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this u (List.mem_range.mpr h))
  · have : r20Num u = 1024 := by
      unfold r20Num
      split <;> first | omega | rfl
    omega

private theorem r20_spec (u : Nat) (hu : u < 37) :
    theta3 (((20 : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((r20Num u : Rat) / 1024 : Rat) : ℝ) := by
  by_cases h13 : u < 13
  · interval_cases u
    · exact theta3_le_rat_large (c := 20) (aLo := 20) (r := 1025 / 1024) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 59 / 4) (r := 1025 / 1024) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 175 / 16) (r := 1025 / 1024) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 129 / 16) (r := 1025 / 1024) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 95 / 16) (r := 1030 / 1024) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 71 / 16) (r := 1049 / 1024) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 13 / 4) (r := 1107 / 1024) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 19 / 8) (r := 1235 / 1024) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 7 / 4) (r := 1455 / 1024) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 7) (q := 1574 / 1024) (r := 1577 / 1024) (by norm_num) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 10) (q := 1829 / 1024) (r := 1830 / 1024) (by norm_num) (by norm_num) (by norm_num) 10 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 13) (q := 2127 / 1024) (r := 2128 / 1024) (by norm_num) (by norm_num) (by norm_num) 11 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 18) (q := 2472 / 1024) (r := 2473 / 1024) (by norm_num) (by norm_num) (by norm_num) 12 (by norm_num) (by norm_num) (by norm_num)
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

private def mkChernoffSpec20 (beta : Nat) (hβ37 : beta ≤ 37) (ub : Nat)
    (hNat : 485165196 * chernoffSNatR r20Num (beta - 1) ≤ 2048 * ub) :
    ChernoffSpec beta where
  c := 20
  hc_pos := by decide
  fZ := fZ20
  fP := fP20
  hfZ_nn := fun u => by unfold fZ20; positivity
  hfP_nn := fun u => by unfold fP20; positivity
  hfZ := fun u hu => r20_spec u (by omega)
  hfP := fun u hu => by
    have h := r20_spec u (by omega)
    have hge := r20_ge_1024 u
    have hsub : ((r20Num u - 1024 : Nat) : ℝ) = (r20Num u : ℝ) - 1024 := by
      simpa using (Nat.cast_sub hge : ((r20Num u - 1024 : Nat) : ℝ) = (r20Num u : ℝ) - (1024 : Nat))
    unfold fP20
    push_cast at h ⊢
    rw [hsub]
    linarith
  nodeUB := ub
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ20 fP20 (beta - 1) : ℝ) := by
      have h1 := chernoffS_ge_one fZ20 fP20 (fun u => by unfold fZ20; positivity)
        (fun u => by unfold fP20; positivity) (beta - 1)
      have h1R : (1 : ℝ) ≤ (chernoffS fZ20 fP20 (beta - 1) : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.exp ((20 : Rat) : ℝ) * (chernoffS fZ20 fP20 (beta - 1) : ℝ) ≤
        ((485165196 : Rat) : ℝ) * (chernoffS fZ20 fP20 (beta - 1) : ℝ) :=
      mul_le_mul_of_nonneg_right exp20_le hSnn
    have hS : chernoffS fZ20 fP20 (beta - 1) ≤ (chernoffSNatR r20Num (beta - 1) : Rat) / 2048 :=
      chernoffS_le_natR r20Num (beta - 1)
    have hNatQ : ((485165196 * chernoffSNatR r20Num (beta - 1) : Nat) : Rat) ≤
        ((2048 * ub : Nat) : Rat) := by exact_mod_cast hNat
    push_cast at hNatQ
    have hQ : (485165196 : Rat) * chernoffS fZ20 fP20 (beta - 1) ≤ (ub : Rat) := by linarith
    have hR : ((485165196 : Rat) : ℝ) * (chernoffS fZ20 fP20 (beta - 1) : ℝ) ≤ (ub : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa only [Rat.cast_mul, Rat.cast_natCast] using h'
    exact hmul.trans hR

/-! ## Section 3: Instantiated `ChernoffSpec`s for `β ∈ {16, 18, 22, 24, 28, 32, 36}` -/

def nodeUB_beta16 : Nat := 1587766114
def nodeUB_beta18 : Nat := 79718269890
def nodeUB_beta22 : Nat := 1223460954077149
def nodeUB_beta24 : Nat := 373984748009057991
def nodeUB_beta28 : Nat := 232995421773822807236398
def nodeUB_beta32 : Nat := 706551595529264710293108444113
def nodeUB_beta36 : Nat := 39849655570447958653606526680596126380

def chernoffSpec_16 : ChernoffSpec 16 :=
  mkChernoffSpec9 16 (by decide) nodeUB_beta16 (by unfold nodeUB_beta16 chernoffSNatR chernoffHNatR r9Num; decide)

def chernoffSpec_18 : ChernoffSpec 18 :=
  mkChernoffSpec9 18 (by decide) nodeUB_beta18 (by unfold nodeUB_beta18 chernoffSNatR chernoffHNatR r9Num; decide)

def chernoffSpec_22 : ChernoffSpec 22 :=
  mkChernoffSpec9 22 (by decide) nodeUB_beta22 (by unfold nodeUB_beta22 chernoffSNatR chernoffHNatR r9Num; decide)

def chernoffSpec_24 : ChernoffSpec 24 :=
  mkChernoffSpec9 24 (by decide) nodeUB_beta24 (by unfold nodeUB_beta24 chernoffSNatR chernoffHNatR r9Num; decide)

def chernoffSpec_28 : ChernoffSpec 28 :=
  mkChernoffSpec13 28 (by decide) nodeUB_beta28 (by unfold nodeUB_beta28 chernoffSNatR chernoffHNatR r13Num; decide)

def chernoffSpec_32 : ChernoffSpec 32 :=
  mkChernoffSpec13 32 (by decide) nodeUB_beta32 (by unfold nodeUB_beta32 chernoffSNatR chernoffHNatR r13Num; decide)

def chernoffSpec_36 : ChernoffSpec 36 :=
  mkChernoffSpec20 36 (by decide) nodeUB_beta36 (by unfold nodeUB_beta36 chernoffSNatR chernoffHNatR r20Num; decide)

/-! ## Section 4: Eight Certified `dim-64..100` (`5.9 Gb`) Cohn–Elkies + Gauss–Seidel Targets -/

def cfg_dim64_b24_t29 : BkzConfig := ⟨64, 24, 29⟩
def cycleBound_dim64_b24_t29 : Nat := 179321014575207880517999059826
def spaceBound_dim64_b24_t29 : Nat := 5885112584

theorem cert_ce_gs_dim64_b24_t29 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b24_t29)
      cycleBound_dim64_b24_t29 spaceBound_dim64_b24_t29 6929 1000 :=
  mkTargetCertCEGS chernoffSpec_24
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b24_t29 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b24_t29 spaceBound_dim64_b24_t29 6929 1000
      (by decide) (by decide) (by unfold cfg_dim64_b24_t29 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim64_b24_t29 chernoffSpec_24 mkChernoffSpec9 nodeUB_beta24
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim64_b24_t29; decide)
    target_ce_gs_dim64_beta24_t29
    (by decide)

def cfg_dim64_b32_t30 : BkzConfig := ⟨64, 32, 30⟩
def cycleBound_dim64_b32_t30 : Nat := 455017036504349074705431317553862847468527
def spaceBound_dim64_b32_t30 : Nat := 5907195144

theorem cert_ce_gs_dim64_b32_t30 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b32_t30)
      cycleBound_dim64_b32_t30 spaceBound_dim64_b32_t30 1337 250 :=
  mkTargetCertCEGS chernoffSpec_32
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b32_t30 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b32_t30 spaceBound_dim64_b32_t30 1337 250
      (by decide) (by decide) (by unfold cfg_dim64_b32_t30 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim64_b32_t30 chernoffSpec_32 mkChernoffSpec13 nodeUB_beta32
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim64_b32_t30; decide)
    target_ce_gs_dim64_beta32_t30
    (by decide)

def cfg_dim64_b36_t16 : BkzConfig := ⟨64, 36, 16⟩
def cycleBound_dim64_b36_t16 : Nat := 15269024289246643222928667475762338191851875264921
def spaceBound_dim64_b36_t16 : Nat := 5920399112

theorem cert_ce_gs_dim64_b36_t16 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b36_t16)
      cycleBound_dim64_b36_t16 spaceBound_dim64_b36_t16 4867 1000 :=
  mkTargetCertCEGS chernoffSpec_36
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b36_t16 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b36_t16 spaceBound_dim64_b36_t16 4867 1000
      (by decide) (by decide) (by unfold cfg_dim64_b36_t16 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim64_b36_t16 chernoffSpec_36 mkChernoffSpec20 nodeUB_beta36
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim64_b36_t16; decide)
    target_ce_gs_dim64_beta36_t16
    (by decide)

def cfg_dim72_b32_t30 : BkzConfig := ⟨72, 32, 30⟩
def cycleBound_dim72_b32_t30 : Nat := 646263294817441847124591497580226855470727
def spaceBound_dim72_b32_t30 : Nat := 5913033736

theorem cert_ce_gs_dim72_b32_t30 :
    RiscvPrefixCertificate 72 (bkzImage cfg_dim72_b32_t30)
      cycleBound_dim72_b32_t30 spaceBound_dim72_b32_t30 6539 1000 :=
  mkTargetCertCEGS chernoffSpec_32
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim72_b32_t30 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 72 cfg_dim72_b32_t30 spaceBound_dim72_b32_t30 6539 1000
      (by decide) (by decide) (by unfold cfg_dim72_b32_t30 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim72_b32_t30 chernoffSpec_32 mkChernoffSpec13 nodeUB_beta32
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim72_b32_t30; decide)
    target_ce_gs_dim72_beta32_t30
    (by decide)

def cfg_dim80_b28_t40 : BkzConfig := ⟨80, 28, 40⟩
def cycleBound_dim80_b28_t40 : Nat := 344034586978722045117253046849133457
def spaceBound_dim80_b28_t40 : Nat := 5904473352

theorem cert_ce_gs_dim80_b28_t40 :
    RiscvPrefixCertificate 80 (bkzImage cfg_dim80_b28_t40)
      cycleBound_dim80_b28_t40 spaceBound_dim80_b28_t40 9309 1000 :=
  mkTargetCertCEGS chernoffSpec_28
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim80_b28_t40 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 80 cfg_dim80_b28_t40 spaceBound_dim80_b28_t40 9309 1000
      (by decide) (by decide) (by unfold cfg_dim80_b28_t40 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim80_b28_t40 chernoffSpec_28 mkChernoffSpec13 nodeUB_beta28
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim80_b28_t40; decide)
    target_ce_gs_dim80_beta28_t40
    (by decide)

def cfg_dim88_b22_t65 : BkzConfig := ⟨88, 22, 65⟩
def cycleBound_dim88_b22_t65 : Nat := 4145440568163986747906826092
def spaceBound_dim88_b22_t65 : Nat := 5889082376

theorem cert_ce_gs_dim88_b22_t65 :
    RiscvPrefixCertificate 88 (bkzImage cfg_dim88_b22_t65)
      cycleBound_dim88_b22_t65 spaceBound_dim88_b22_t65 799 50 :=
  mkTargetCertCEGS chernoffSpec_22
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim88_b22_t65 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 88 cfg_dim88_b22_t65 spaceBound_dim88_b22_t65 799 50
      (by decide) (by decide) (by unfold cfg_dim88_b22_t65 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim88_b22_t65 chernoffSpec_22 mkChernoffSpec9 nodeUB_beta22
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim88_b22_t65; decide)
    target_ce_gs_dim88_beta22_t65
    (by decide)

def cfg_dim96_b18_t100 : BkzConfig := ⟨96, 18, 100⟩
def cycleBound_dim96_b18_t100 : Nat := 1696184530180100597499171557
def spaceBound_dim96_b18_t100 : Nat := 5880234504

theorem cert_ce_gs_dim96_b18_t100 :
    RiscvPrefixCertificate 96 (bkzImage cfg_dim96_b18_t100)
      cycleBound_dim96_b18_t100 spaceBound_dim96_b18_t100 2793 100 :=
  mkTargetCertCEGS chernoffSpec_18
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim96_b18_t100 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 96 cfg_dim96_b18_t100 spaceBound_dim96_b18_t100 2793 100
      (by decide) (by decide) (by unfold cfg_dim96_b18_t100 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim96_b18_t100 chernoffSpec_18 mkChernoffSpec9 nodeUB_beta18
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim96_b18_t100; decide)
    target_ce_gs_dim96_beta18_t100
    (by decide)

def cfg_dim100_b16_t135 : BkzConfig := ⟨100, 16, 135⟩
def cycleBound_dim100_b16_t135 : Nat := 2385720453755321855672018932
def spaceBound_dim100_b16_t135 : Nat := 5875975304

theorem cert_ce_gs_dim100_b16_t135 :
    RiscvPrefixCertificate 100 (bkzImage cfg_dim100_b16_t135)
      cycleBound_dim100_b16_t135 spaceBound_dim100_b16_t135 1957 50 :=
  mkTargetCertCEGS chernoffSpec_16
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim100_b16_t135 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 100 cfg_dim100_b16_t135 spaceBound_dim100_b16_t135 1957 50
      (by decide) (by decide) (by unfold cfg_dim100_b16_t135 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpper cfg_dim100_b16_t135 chernoffSpec_16 mkChernoffSpec9 nodeUB_beta16
          blk03CyclesBound blk04CyclesBound enumNodeCycles
          blk07CyclesBound blk07BodyBound blk08CyclesBound blk09CyclesBound blk10CyclesBound
          blk13CyclesBound blk14CyclesBound insertCyclesCap detLimbBound
          cycleBound_dim100_b16_t135; decide)
    target_ce_gs_dim100_beta16_t135
    (by decide)

#print axioms cert_ce_gs_dim64_b24_t29
#print axioms cert_ce_gs_dim64_b32_t30
#print axioms cert_ce_gs_dim64_b36_t16
#print axioms cert_ce_gs_dim72_b32_t30
#print axioms cert_ce_gs_dim80_b28_t40
#print axioms cert_ce_gs_dim88_b22_t65
#print axioms cert_ce_gs_dim96_b18_t100
#print axioms cert_ce_gs_dim100_b16_t135

end HermiteSVP.Bkz.Targets
