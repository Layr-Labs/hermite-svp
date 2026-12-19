import Submission.Bkz.BkzCoroutineExecution
import Submission.BkzMath.Blichfeldt

/-!
# Parametric Target Library for `dim-1024` (`entryBits = 544`, native `δ = 99/100`)

Instantiates `RiscvPrefixCertificate` for `dim-1024` Deterministic Primal BKZ-44
(`T = 73164`, Blichfeldt 1914 bound, `γ = 6136131498 / 1`) on top of
`BkzCoroutineExecution` with the Poisson-summation `θ₃` Chernoff–Gaussian enumeration bound (`c = 18`):
- Exact tight Poisson-`θ₃` Chernoff–Gaussian node upper bound `chernoffSpec_44.nodeUB`
  (`9.747 × 10^54`) and exact closed-form `cycleBound` (`W ≈ 3.524 × 10^75 < 2^256`,
  `32.9×` headroom) and exact `spaceBound` (`S = 2386519093704 < 2^60`).
- Native `< 2^544` post-insertion entry bound via `postInsertBoundCheck99 1024 1024 44 (2^544) = true`.
- Strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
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

/-- Sum of `enumNodeCyclesAt cfg pos (min (pos + cfg.beta) cfg.maxDim)` over `pos = 0 .. m - 1`. -/
def tourNodeCyclesSum (cfg : BkzConfig) : Nat → Nat
  | 0 => 0
  | m + 1 => tourNodeCyclesSum cfg m + enumNodeCyclesAt cfg m (min (m + cfg.beta) cfg.maxDim)

private theorem tourPosSum_eq_factored (cfg : BkzConfig) (nodeUB : Nat) :
    ∀ m, tourPosSum cfg nodeUB m =
      3 * tourNodeCyclesSum cfg m * nodeUB +
        m * (blk03CyclesBound cfg + blk04CyclesBound cfg + 64 +
          insertCyclesCap cfg + CellRiscv64.coreBudget + 64)
  | 0 => by simp [tourPosSum, tourNodeCyclesSum]
  | m + 1 => by
    rw [tourPosSum, tourNodeCyclesSum, tourPosSum_eq_factored cfg nodeUB m]
    unfold posStepCapAt enumCyclesBoundAt
    ring

/-- Exact closed-form cycle upper bound using `CellRiscv64.final_room`
(`coreBudget ≤ 805782724422417952356658250755`), factored `tourNodeCyclesSum`,
and a proven `ChernoffSpec` `nodeUB`. -/
def exactCyclesUpper (cfg : BkzConfig) (nodeUB : Nat) : Nat :=
  let coreHi := 805782724422417952356658250755
  let tourB :=
    3 * tourNodeCyclesSum cfg (cfg.maxDim - 1) * nodeUB +
      (cfg.maxDim - 1) * (blk03CyclesBound cfg + blk04CyclesBound cfg + 64 +
        insertCyclesCap cfg + coreHi + 64) + 20
  coreHi + 38 + cfg.tours * tourB + 300002

theorem bkzTotalCyclesCapOf_le_exact (cfg : BkzConfig) (nodeUB : Nat) :
    bkzTotalCyclesCapOf cfg nodeUB ≤ exactCyclesUpper cfg nodeUB := by
  have hcore : CellRiscv64.coreBudget ≤ 805782724422417952356658250755 :=
    le_trans (Nat.le_add_right _ 300000) CellRiscv64.final_room
  unfold bkzTotalCyclesCapOf tourCapOf exactCyclesUpper
  rw [tourPosSum_eq_factored]
  dsimp only
  generalize CellRiscv64.coreBudget = cb at hcore ⊢
  have h1 : blk03CyclesBound cfg + blk04CyclesBound cfg + 64 + insertCyclesCap cfg + cb + 64 ≤
      blk03CyclesBound cfg + blk04CyclesBound cfg + 64 + insertCyclesCap cfg +
        805782724422417952356658250755 + 64 := by omega
  have h2 := Nat.mul_le_mul_left (cfg.maxDim - 1) h1
  have h3 := Nat.mul_le_mul_left cfg.tours (show
      3 * tourNodeCyclesSum cfg (cfg.maxDim - 1) * nodeUB +
        (cfg.maxDim - 1) * (blk03CyclesBound cfg + blk04CyclesBound cfg + 64 +
          insertCyclesCap cfg + cb + 64) + 20 ≤
      3 * tourNodeCyclesSum cfg (cfg.maxDim - 1) * nodeUB +
        (cfg.maxDim - 1) * (blk03CyclesBound cfg + blk04CyclesBound cfg + 64 +
          insertCyclesCap cfg + 805782724422417952356658250755 + 64) + 20 by omega)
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
    (h1 : maxDim ≤ 1024) (h2 : maxDim ≤ cfg.maxDim) (h3 : cfg.valid)
    (h4 : outputLimbs maxDim a b ≤ 9)
    (h5 : 33 * WORD_BITS + 8 * (21592 + inputBytes maxDim maxDim + outputBytes maxDim maxDim a b) +
          8 * totalScratchBytes cfg + 8 ≤ S)
    (h6 : S < 2 ^ 60) : BkzSpaceOk maxDim cfg S a b :=
  ⟨h1, h2, h3, h4, by unfold fixedSpaceBits; rw [bkzImage_byteSize]; exact h5, h6⟩

private theorem mkTargetCertBlich {maxDim cycleBound spaceBound gammaNum gammaDen : Nat}
    {cfg : BkzConfig} (ch : ChernoffSpec cfg.beta)
    (hdim : SupportedDimension maxDim)
    (hcyc : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES)
    (hmult : 0 < gammaNum ∧ 0 < gammaDen)
    (hs : BkzSpaceOk maxDim cfg spaceBound gammaNum gammaDen)
    (hβ2 : 2 ≤ cfg.beta) (hβ44 : cfg.beta ≤ 44)
    (htours1 : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    (hW : exactCyclesUpper cfg ch.nodeUB ≤ cycleBound)
    (hgamma : ∀ j, 1 ≤ j → j ≤ maxDim →
      bkzHermiteBound gammaBarRatBlich (99 / 100) j cfg.beta cfg.tours ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (hpost : postInsertBoundCheck99 maxDim maxDim cfg.beta (2 ^ 544) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate_gen hdim hcyc hmult hs ch hβ2 (by omega) htours1 htours_lt
    ((bkzTotalCyclesCapOf_le_exact cfg ch.nodeUB).trans hW)
    (fun _hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_blich hkn hβ44 htours1 gammaNum gammaDen hgamma bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99_mono_k hj hpost)

private theorem mkTargetCertBlichGS {maxDim cycleBound spaceBound gammaNum gammaDen : Nat}
    {cfg : BkzConfig} (ch : ChernoffSpec cfg.beta)
    (hdim : SupportedDimension maxDim)
    (hcyc : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES)
    (hmult : 0 < gammaNum ∧ 0 < gammaDen)
    (hs : BkzSpaceOk maxDim cfg spaceBound gammaNum gammaDen)
    (hβ2 : 2 ≤ cfg.beta) (hβ45 : cfg.beta ≤ 45)
    (htours1 : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    (hW : exactCyclesUpper cfg ch.nodeUB ≤ cycleBound)
    (hgamma : ∀ j, 1 ≤ j → j ≤ maxDim →
      bkzHermiteBoundGS gammaBarRatBlich (99 / 100) j cfg.beta cfg.tours ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (hpost : postInsertBoundCheck99 maxDim maxDim cfg.beta (2 ^ 544) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate_gen hdim hcyc hmult hs ch hβ2 (by omega) htours1 htours_lt
    ((bkzTotalCyclesCapOf_le_exact cfg ch.nodeUB).trans hW)
    (fun _hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_blich_gs hkn hβ45 htours1 gammaNum gammaDen hgamma bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99_mono_k hj hpost)

/-! ## Section 2: Poisson-`θ₃` Chernoff–Gaussian Spec for `β = 44, 45` (`c = 18`) -/

private def r18Num : Nat → Nat
  | 0 => 1025 | 1 => 1025 | 2 => 1025 | 3 => 1026 | 4 => 1034 | 5 => 1065 | 6 => 1139 | 7 => 1256
  | 8 => 1435 | 9 => 1661 | 10 => 1929 | 11 => 2243 | 12 => 2607 | 13 => 3030 | 14 => 3522
  | 15 => 4094 | 16 => 4759 | 17 => 5532 | 18 => 6431 | 19 => 7475 | 20 => 8690 | 21 => 10101
  | 22 => 11742 | 23 => 13650 | 24 => 15867 | 25 => 18445 | 26 => 21442 | 27 => 24925
  | 28 => 28975 | 29 => 33682 | 30 => 39154 | 31 => 45516 | 32 => 52911 | 33 => 61507
  | 34 => 71500 | 35 => 83117 | 36 => 96622 | 37 => 112320 | 38 => 130569 | 39 => 151783
  | 40 => 176444 | 41 => 205112 | 42 => 238438 | 43 => 277178 | 44 => 322213 | _ => 1024

private def r18TailCheck (u : Nat) : Bool :=
  if u < 12 then true
  else
    let q := r18Num u - 1
    decide (1024 ≤ r18Num u ∧ r18Num u = q + 1 ∧ q ≤ 10000000 ∧
      3141593 * 1048576 * 50 ^ u ≤ 1000000 * 18 * q ^ 2 * 37 ^ u ∧
      20 * 10000 * 18 * 37 ^ u ≤ 98696 * 50 ^ u)

private theorem r18TailCheck_all : (List.range 45).all r18TailCheck = true := by decide

private theorem r18_ge_1024 (u : Nat) : 1024 ≤ r18Num u := by
  by_cases h : u < 45
  · have : (List.range 45).all (fun k => decide (1024 ≤ r18Num k)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this u (List.mem_range.mpr h))
  · have : r18Num u = 1024 := by
      unfold r18Num
      split <;> first | omega | rfl
    omega

private theorem r18_spec (u : Nat) (hu : u < 45) :
    theta3 (((18 : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((r18Num u : Rat) / 1024 : Rat) : ℝ) := by
  by_cases h12 : u < 12
  · interval_cases u
    · exact theta3_le_rat_large (c := 18) (aLo := 288 / 16) (r := 1025 / 1024) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 18) (aLo := 213 / 16) (r := 1025 / 1024) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 18) (aLo := 157 / 16) (r := 1025 / 1024) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 18) (aLo := 116 / 16) (r := 1026 / 1024) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 18) (aLo := 86 / 16) (r := 1034 / 1024) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 18) (aLo := 63 / 16) (r := 1065 / 1024) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 18) (aLo := 47 / 16) (r := 1139 / 1024) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 18) (yLo := 18 / 4) (q := 1228 / 1024) (r := 1256 / 1024) (by norm_num) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 18) (yLo := 24 / 4) (q := 1427 / 1024) (r := 1435 / 1024) (by norm_num) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 18) (yLo := 32 / 4) (q := 1659 / 1024) (r := 1661 / 1024) (by norm_num) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 18) (yLo := 44 / 4) (q := 1928 / 1024) (r := 1929 / 1024) (by norm_num) (by norm_num) (by norm_num) 10 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 18) (yLo := 60 / 4) (q := 2242 / 1024) (r := 2243 / 1024) (by norm_num) (by norm_num) (by norm_num) 11 (by norm_num) (by norm_num) (by norm_num)
  · have hchk : r18TailCheck u = true := List.all_eq_true.mp r18TailCheck_all u (List.mem_range.mpr hu)
    unfold r18TailCheck at hchk
    simp only [h12, ↓reduceIte] at hchk
    rcases of_decide_eq_true hchk with ⟨_, heq, hq_lt, hsq, hy20⟩
    have h := theta3_le_nat_tail (cNat := 18) (qNum := r18Num u - 1) (u := u) (by decide) hsq hy20 hq_lt
    rwa [← heq] at h

private def fZ18 (u : Nat) : Rat := (r18Num u : Rat) / 1024
private def fP18 (u : Nat) : Rat := ((r18Num u - 1024 : Nat) : Rat) / 2048

private theorem exp18_le : Real.exp ((18 : Rat) : ℝ) ≤ ((65659970 : Rat) : ℝ) := by
  simpa using exp_nat_le 18 65659970 (by norm_num)

private theorem chernoffS_18_43_le :
    (65659970 : Rat) * chernoffS fZ18 fP18 43 ≤
      (9746593938162589109369296008493293351372816315548686348 : Rat) := by
  have hS : chernoffS fZ18 fP18 43 ≤ (chernoffSNatR r18Num 43 : Rat) / 2048 :=
    chernoffS_le_natR r18Num 43
  have hNat : 65659970 * chernoffSNatR r18Num 43 ≤
      2048 * 9746593938162589109369296008493293351372816315548686348 := by
    decide
  have hNatQ : ((65659970 * chernoffSNatR r18Num 43 : Nat) : Rat) ≤
      ((2048 * 9746593938162589109369296008493293351372816315548686348 : Nat) : Rat) := by
    exact_mod_cast hNat
  push_cast at hNatQ
  linarith

def chernoffSpec_44 : ChernoffSpec 44 where
  c := 18
  hc_pos := by decide
  fZ := fZ18
  fP := fP18
  hfZ_nn := fun u => by unfold fZ18; positivity
  hfP_nn := fun u => by unfold fP18; positivity
  hfZ := fun u hu => r18_spec u (by omega)
  hfP := fun u hu => by
    have h := r18_spec u (by omega)
    have hge := r18_ge_1024 u
    have hsub : ((r18Num u - 1024 : Nat) : ℝ) = (r18Num u : ℝ) - 1024 := by
      simpa using (Nat.cast_sub hge : ((r18Num u - 1024 : Nat) : ℝ) = (r18Num u : ℝ) - (1024 : Nat))
    unfold fP18
    push_cast at h ⊢
    rw [hsub]
    linarith
  nodeUB := 9746593938162589109369296008493293351372816315548686348
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ18 fP18 43 : ℝ) := by
      have h1 := chernoffS_ge_one fZ18 fP18 (fun u => by unfold fZ18; positivity)
        (fun u => by unfold fP18; positivity) 43
      have h1R : (1 : ℝ) ≤ (chernoffS fZ18 fP18 43 : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.exp ((18 : Rat) : ℝ) * (chernoffS fZ18 fP18 43 : ℝ) ≤
        ((65659970 : Rat) : ℝ) * (chernoffS fZ18 fP18 43 : ℝ) :=
      mul_le_mul_of_nonneg_right exp18_le hSnn
    have hrat : ((65659970 : Rat) : ℝ) * (chernoffS fZ18 fP18 43 : ℝ) ≤
        ((9746593938162589109369296008493293351372816315548686348 : Nat) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr chernoffS_18_43_le
      simpa only [Rat.cast_mul, Rat.cast_ofNat, Nat.cast_ofNat] using h'
    exact hmul.trans hrat

/-! ## Section 3: `dim-1024` Deterministic Primal BKZ-44 (`T = 73164`, Blichfeldt 1914) -/

def cfg_dim1024_b44_t73164 : BkzConfig := ⟨1024, 44, 73164⟩
def cycleBound_dim1024_b44_t73164 : Nat :=
  368224976807167455509997851140055198140507407806146061764247977801121352143
def spaceBound_dim1024_b44_t73164 : Nat := 2386519093704

private theorem postInsert_dim1024_b44 :
    postInsertBoundCheck99 1024 1024 44 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 1024 = 272 := by decide
  rw [hbits]
  norm_num

theorem cert_blich_dim1024_b44_t73164 :
    RiscvPrefixCertificate 1024 (bkzImage cfg_dim1024_b44_t73164)
      cycleBound_dim1024_b44_t73164 spaceBound_dim1024_b44_t73164 6136131498 1 :=
  mkTargetCertBlich chernoffSpec_44
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim1024_b44_t73164 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 1024 cfg_dim1024_b44_t73164 spaceBound_dim1024_b44_t73164 6136131498 1
      (by decide) (by decide) (by unfold cfg_dim1024_b44_t73164 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_44; decide)
    target_blich_dim1024_beta44
    postInsert_dim1024_b44

#print axioms cert_blich_dim1024_b44_t73164

/-! ## Section 4: `dim-1024` Deterministic Primal BKZ-45 (`T = 1608`, Gauss–Seidel + Blichfeldt 1914) -/

private theorem chernoffS_18_44_le :
    (65659970 : Rat) * chernoffS fZ18 fP18 44 ≤
      (3066874289645685863962118139438134307251844983416008201642 : Rat) := by
  have hS : chernoffS fZ18 fP18 44 ≤ (chernoffSNatR r18Num 44 : Rat) / 2048 :=
    chernoffS_le_natR r18Num 44
  have hNat : 65659970 * chernoffSNatR r18Num 44 ≤
      2048 * 3066874289645685863962118139438134307251844983416008201642 := by
    decide
  have hNatQ : ((65659970 * chernoffSNatR r18Num 44 : Nat) : Rat) ≤
      ((2048 * 3066874289645685863962118139438134307251844983416008201642 : Nat) : Rat) := by
    exact_mod_cast hNat
  push_cast at hNatQ
  linarith

def chernoffSpec_45 : ChernoffSpec 45 where
  c := 18
  hc_pos := by decide
  fZ := fZ18
  fP := fP18
  hfZ_nn := fun u => by unfold fZ18; positivity
  hfP_nn := fun u => by unfold fP18; positivity
  hfZ := fun u hu => r18_spec u hu
  hfP := fun u hu => by
    have h := r18_spec u hu
    have hge := r18_ge_1024 u
    have hsub : ((r18Num u - 1024 : Nat) : ℝ) = (r18Num u : ℝ) - 1024 := by
      simpa using (Nat.cast_sub hge : ((r18Num u - 1024 : Nat) : ℝ) = (r18Num u : ℝ) - (1024 : Nat))
    unfold fP18
    push_cast at h ⊢
    rw [hsub]
    linarith
  nodeUB := 3066874289645685863962118139438134307251844983416008201642
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ18 fP18 44 : ℝ) := by
      have h1 := chernoffS_ge_one fZ18 fP18 (fun u => by unfold fZ18; positivity)
        (fun u => by unfold fP18; positivity) 44
      have h1R : (1 : ℝ) ≤ (chernoffS fZ18 fP18 44 : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.exp ((18 : Rat) : ℝ) * (chernoffS fZ18 fP18 44 : ℝ) ≤
        ((65659970 : Rat) : ℝ) * (chernoffS fZ18 fP18 44 : ℝ) :=
      mul_le_mul_of_nonneg_right exp18_le hSnn
    have hrat : ((65659970 : Rat) : ℝ) * (chernoffS fZ18 fP18 44 : ℝ) ≤
        ((3066874289645685863962118139438134307251844983416008201642 : Nat) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr chernoffS_18_44_le
      simpa only [Rat.cast_mul, Rat.cast_ofNat, Nat.cast_ofNat] using h'
    exact hmul.trans hrat

def cfg_dim1024_b45_t1608 : BkzConfig := ⟨1024, 45, 1608⟩
def cycleBound_dim1024_b45_t1608 : Nat :=
  2606590628423927417246424141073191031903562536269757133614353286382080862987
def spaceBound_dim1024_b45_t1608 : Nat := 2386928747912

private theorem postInsert_dim1024_b45 :
    postInsertBoundCheck99 1024 1024 45 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 1024 = 272 := by decide
  rw [hbits]
  norm_num

theorem cert_blich_dim1024_b45_t1608 :
    RiscvPrefixCertificate 1024 (bkzImage cfg_dim1024_b45_t1608)
      cycleBound_dim1024_b45_t1608 spaceBound_dim1024_b45_t1608 4546992842 1 :=
  mkTargetCertBlichGS chernoffSpec_45
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim1024_b45_t1608 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 1024 cfg_dim1024_b45_t1608 spaceBound_dim1024_b45_t1608 4546992842 1
      (by decide) (by decide) (by unfold cfg_dim1024_b45_t1608 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_45; decide)
    target_blich_dim1024_beta45_gs
    postInsert_dim1024_b45

#print axioms cert_blich_dim1024_b45_t1608

/-! ## Section 5: `dim-1024` Deterministic Primal BKZ-24 (`T = 4760`, Gauss–Seidel + Blichfeldt 1914, `c = 9`) -/

private def r9Num : Nat → Nat
  | 0 => 1025 | 1 => 1027 | 2 => 1040 | 3 => 1081 | 4 => 1174 | 5 => 1308 | 6 => 1498 | 7 => 1737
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
    · exact theta3_le_rat_small (c := 9) (yLo := 19 / 4) (q := 1285 / 1024) (r := 1308 / 1024) (by norm_num) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 9) (yLo := 13 / 2) (q := 1493 / 1024) (r := 1498 / 1024) (by norm_num) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 9) (yLo := 9) (q := 1736 / 1024) (r := 1737 / 1024) (by norm_num) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 9) (yLo := 12) (q := 2018 / 1024) (r := 2019 / 1024) (by norm_num) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 9) (yLo := 65 / 4) (q := 2346 / 1024) (r := 2347 / 1024) (by norm_num) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num) (by norm_num)
  · have hchk : r9TailCheck u = true := List.all_eq_true.mp r9TailCheck_all u (List.mem_range.mpr hu)
    unfold r9TailCheck at hchk
    simp only [h10, ↓reduceIte] at hchk
    rcases of_decide_eq_true hchk with ⟨_, heq, hq_lt, hsq, hy20⟩
    have h := theta3_le_nat_tail (cNat := 9) (qNum := r9Num u - 1) (u := u) (by decide) hsq hy20 hq_lt
    rwa [← heq] at h

private def fZ9 (u : Nat) : Rat := (r9Num u : Rat) / 1024
private def fP9 (u : Nat) : Rat := ((r9Num u - 1024 : Nat) : Rat) / 2048

private theorem exp9_le : Real.exp ((9 : Rat) : ℝ) ≤ ((8104 : Rat) : ℝ) := by
  simpa using exp_nat_le 9 8104 (by norm_num)

private theorem chernoffS_9_23_le :
    (8104 : Rat) * chernoffS fZ9 fP9 23 ≤ (360658717917987537 : Rat) := by
  have hS : chernoffS fZ9 fP9 23 ≤ (chernoffSNatR r9Num 23 : Rat) / 2048 :=
    chernoffS_le_natR r9Num 23
  have hNat : 8104 * chernoffSNatR r9Num 23 ≤ 2048 * 360658717917987537 := by decide
  have hNatQ : ((8104 * chernoffSNatR r9Num 23 : Nat) : Rat) ≤
      ((2048 * 360658717917987537 : Nat) : Rat) := by exact_mod_cast hNat
  push_cast at hNatQ
  linarith

def chernoffSpec_24 : ChernoffSpec 24 where
  c := 9
  hc_pos := by decide
  fZ := fZ9
  fP := fP9
  hfZ_nn := fun u => by unfold fZ9; positivity
  hfP_nn := fun u => by unfold fP9; positivity
  hfZ := fun u hu => r9_spec u hu
  hfP := fun u hu => by
    have h := r9_spec u hu
    have hge := r9_ge_1024 u
    have hsub : ((r9Num u - 1024 : Nat) : ℝ) = (r9Num u : ℝ) - 1024 := by
      simpa using (Nat.cast_sub hge : ((r9Num u - 1024 : Nat) : ℝ) = (r9Num u : ℝ) - (1024 : Nat))
    unfold fP9
    push_cast at h ⊢
    rw [hsub]
    linarith
  nodeUB := 360658717917987537
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ9 fP9 23 : ℝ) := by
      have h1 := chernoffS_ge_one fZ9 fP9 (fun u => by unfold fZ9; positivity)
        (fun u => by unfold fP9; positivity) 23
      have h1R : (1 : ℝ) ≤ (chernoffS fZ9 fP9 23 : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.exp ((9 : Rat) : ℝ) * (chernoffS fZ9 fP9 23 : ℝ) ≤
        ((8104 : Rat) : ℝ) * (chernoffS fZ9 fP9 23 : ℝ) :=
      mul_le_mul_of_nonneg_right exp9_le hSnn
    have hrat : ((8104 : Rat) : ℝ) * (chernoffS fZ9 fP9 23 : ℝ) ≤
        ((360658717917987537 : Nat) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr chernoffS_9_23_le
      simpa only [Rat.cast_mul, Rat.cast_ofNat, Nat.cast_ofNat] using h'
    exact hmul.trans hrat

def cfg_dim1024_b24_t4760 : BkzConfig := ⟨1024, 24, 4760⟩
def cycleBound_dim1024_b24_t4760 : Nat := 4401324797240750305336115843313101955
def spaceBound_dim1024_b24_t4760 : Nat := 2380215040200

private theorem postInsert_dim1024_b24 :
    postInsertBoundCheck99 1024 1024 24 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 1024 = 272 := by decide
  rw [hbits]
  norm_num

theorem cert_blich_dim1024_b24_t4760 :
    RiscvPrefixCertificate 1024 (bkzImage cfg_dim1024_b24_t4760)
      cycleBound_dim1024_b24_t4760 spaceBound_dim1024_b24_t4760 61982520903793 1 :=
  mkTargetCertBlichGS chernoffSpec_24
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim1024_b24_t4760 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 1024 cfg_dim1024_b24_t4760 spaceBound_dim1024_b24_t4760 61982520903793 1
      (by decide) (by decide) (by unfold cfg_dim1024_b24_t4760 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_24; decide)
    target_blich_dim1024_beta24_gs
    postInsert_dim1024_b24

#print axioms cert_blich_dim1024_b24_t4760

/-! ## Section 6: `dim-1024` Deterministic Primal BKZ-32 (`T = 2660`, Gauss–Seidel + Blichfeldt 1914, `c = 13`) -/

private def r13Num : Nat → Nat
  | 0 => 1025 | 1 => 1025 | 2 => 1026 | 3 => 1035 | 4 => 1068 | 5 => 1147 | 6 => 1302 | 7 => 1453
  | 8 => 1680 | 9 => 1953 | 10 => 2270 | 11 => 2639 | 12 => 3067 | 13 => 3565 | 14 => 4144
  | 15 => 4817 | 16 => 5600 | 17 => 6509 | 18 => 7567 | 19 => 8796 | 20 => 10225 | 21 => 11886
  | 22 => 13817 | 23 => 16061 | 24 => 18671 | 25 => 21704 | 26 => 25230 | 27 => 29329 | 28 => 34094
  | 29 => 39633 | 30 => 46072 | 31 => 53558 | _ => 1024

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
      split <;> omega
    omega

private theorem r13_spec (u : Nat) (hu : u < 32) :
    theta3 (((13 : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((r13Num u : Rat) / 1024 : Rat) : ℝ) := by
  by_cases h11 : u < 11
  · interval_cases u
    · exact theta3_le_rat_large (c := 13) (aLo := 13) (r := 1025 / 1024) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 153 / 16) (r := 1025 / 1024) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 113 / 16) (r := 1026 / 1024) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 21 / 4) (r := 1035 / 1024) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 31 / 8) (r := 1068 / 1024) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 23 / 8) (r := 1147 / 1024) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 13) (aLo := 17 / 8) (r := 1302 / 1024) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 13) (yLo := 6) (q := 1445 / 1024) (r := 1453 / 1024) (by norm_num) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 13) (yLo := 33 / 4) (q := 1679 / 1024) (r := 1680 / 1024) (by norm_num) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 13) (yLo := 45 / 4) (q := 1952 / 1024) (r := 1953 / 1024) (by norm_num) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 13) (yLo := 61 / 4) (q := 2269 / 1024) (r := 2270 / 1024) (by norm_num) (by norm_num) (by norm_num) 10 (by norm_num) (by norm_num) (by norm_num)
  · have hchk : r13TailCheck u = true := List.all_eq_true.mp r13TailCheck_all u (List.mem_range.mpr hu)
    unfold r13TailCheck at hchk
    simp only [h11, ↓reduceIte] at hchk
    rcases of_decide_eq_true hchk with ⟨_, heq, hq_lt, hsq, hy20⟩
    have h := theta3_le_nat_tail (cNat := 13) (qNum := r13Num u - 1) (u := u) (by decide) hsq hy20 hq_lt
    rwa [← heq] at h

private def fZ13 (u : Nat) : Rat := (r13Num u : Rat) / 1024
private def fP13 (u : Nat) : Rat := ((r13Num u - 1024 : Nat) : Rat) / 2048

private theorem exp13_le : Real.exp ((13 : Rat) : ℝ) ≤ ((442414 : Rat) : ℝ) := by
  simpa using exp_nat_le 13 442414 (by norm_num)

private theorem chernoffS_13_31_le :
    (442414 : Rat) * chernoffS fZ13 fP13 31 ≤ (559256343293460835357001026517 : Rat) := by
  have hS : chernoffS fZ13 fP13 31 ≤ (chernoffSNatR r13Num 31 : Rat) / 2048 :=
    chernoffS_le_natR r13Num 31
  have hNat : 442414 * chernoffSNatR r13Num 31 ≤ 2048 * 559256343293460835357001026517 := by decide
  have hNatQ : ((442414 * chernoffSNatR r13Num 31 : Nat) : Rat) ≤
      ((2048 * 559256343293460835357001026517 : Nat) : Rat) := by exact_mod_cast hNat
  push_cast at hNatQ
  linarith

def chernoffSpec_32 : ChernoffSpec 32 where
  c := 13
  hc_pos := by decide
  fZ := fZ13
  fP := fP13
  hfZ_nn := fun u => by unfold fZ13; positivity
  hfP_nn := fun u => by unfold fP13; positivity
  hfZ := fun u hu => r13_spec u hu
  hfP := fun u hu => by
    have h := r13_spec u hu
    have hge := r13_ge_1024 u
    have hsub : ((r13Num u - 1024 : Nat) : ℝ) = (r13Num u : ℝ) - 1024 := by
      simpa using (Nat.cast_sub hge : ((r13Num u - 1024 : Nat) : ℝ) = (r13Num u : ℝ) - (1024 : Nat))
    unfold fP13
    push_cast at h ⊢
    rw [hsub]
    linarith
  nodeUB := 559256343293460835357001026517
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ13 fP13 31 : ℝ) := by
      have h1 := chernoffS_ge_one fZ13 fP13 (fun u => by unfold fZ13; positivity)
        (fun u => by unfold fP13; positivity) 31
      have h1R : (1 : ℝ) ≤ (chernoffS fZ13 fP13 31 : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.exp ((13 : Rat) : ℝ) * (chernoffS fZ13 fP13 31 : ℝ) ≤
        ((442414 : Rat) : ℝ) * (chernoffS fZ13 fP13 31 : ℝ) :=
      mul_le_mul_of_nonneg_right exp13_le hSnn
    have hrat : ((442414 : Rat) : ℝ) * (chernoffS fZ13 fP13 31 : ℝ) ≤
        ((559256343293460835357001026517 : Nat) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr chernoffS_13_31_le
      simpa only [Rat.cast_mul, Rat.cast_ofNat, Nat.cast_ofNat] using h'
    exact hmul.trans hrat

def cfg_dim1024_b32_t2660 : BkzConfig := ⟨1024, 32, 2660⟩
def cycleBound_dim1024_b32_t2660 : Nat := 553702365048238398541557009170803544923750851135
def spaceBound_dim1024_b32_t2660 : Nat := 2382304924360

private theorem postInsert_dim1024_b32 :
    postInsertBoundCheck99 1024 1024 32 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 1024 = 272 := by decide
  rw [hbits]
  norm_num

theorem cert_blich_dim1024_b32_t2660 :
    RiscvPrefixCertificate 1024 (bkzImage cfg_dim1024_b32_t2660)
      cycleBound_dim1024_b32_t2660 spaceBound_dim1024_b32_t2660 592529221650 1 :=
  mkTargetCertBlichGS chernoffSpec_32
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim1024_b32_t2660 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 1024 cfg_dim1024_b32_t2660 spaceBound_dim1024_b32_t2660 592529221650 1
      (by decide) (by decide) (by unfold cfg_dim1024_b32_t2660 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_32; decide)
    target_blich_dim1024_beta32_gs
    postInsert_dim1024_b32

#print axioms cert_blich_dim1024_b32_t2660

/-! ## Section 7: `dim-1024` Deterministic Primal BKZ-38 (`T = 1880`, Gauss–Seidel + Blichfeldt 1914, `c = 16`) -/

private def r16Num : Nat → Nat
  | 0 => 1025 | 1 => 1025 | 2 => 1025 | 3 => 1028 | 4 => 1042 | 5 => 1088 | 6 => 1184 | 7 => 1320
  | 8 => 1518 | 9 => 1761 | 10 => 2046 | 11 => 2379 | 12 => 2765 | 13 => 3214 | 14 => 3736
  | 15 => 4342 | 16 => 5048 | 17 => 5868 | 18 => 6821 | 19 => 7929 | 20 => 9217 | 21 => 10714
  | 22 => 12454 | 23 => 14478 | 24 => 16830 | 25 => 19564 | 26 => 22742 | 27 => 26437 | 28 => 30732
  | 29 => 35725 | 30 => 41529 | 31 => 48277 | 32 => 56120 | 33 => 65238 | 34 => 75838 | 35 => 88159
  | 36 => 102483 | 37 => 119133 | _ => 1024

private def r16TailCheck (u : Nat) : Bool :=
  if u < 12 then true
  else
    let q := r16Num u - 1
    decide (1024 ≤ r16Num u ∧ r16Num u = q + 1 ∧ q ≤ 10000000 ∧
      3141593 * 1048576 * 50 ^ u ≤ 1000000 * 16 * q ^ 2 * 37 ^ u ∧
      20 * 10000 * 16 * 37 ^ u ≤ 98696 * 50 ^ u)

private theorem r16TailCheck_all : (List.range 38).all r16TailCheck = true := by decide

private theorem r16_ge_1024 (u : Nat) : 1024 ≤ r16Num u := by
  by_cases h : u < 38
  · have : (List.range 38).all (fun k => decide (1024 ≤ r16Num k)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this u (List.mem_range.mpr h))
  · have : r16Num u = 1024 := by
      unfold r16Num
      split <;> omega
    omega

private theorem r16_spec (u : Nat) (hu : u < 38) :
    theta3 (((16 : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((r16Num u : Rat) / 1024 : Rat) : ℝ) := by
  by_cases h12 : u < 12
  · interval_cases u
    · exact theta3_le_rat_large (c := 16) (aLo := 16) (r := 1025 / 1024) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 16) (aLo := 189 / 16) (r := 1025 / 1024) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 16) (aLo := 35 / 4) (r := 1025 / 1024) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 16) (aLo := 103 / 16) (r := 1028 / 1024) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 16) (aLo := 19 / 4) (r := 1042 / 1024) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 16) (aLo := 7 / 2) (r := 1088 / 1024) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 16) (aLo := 21 / 8) (r := 1184 / 1024) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 16) (yLo := 5) (q := 1302 / 1024) (r := 1320 / 1024) (by norm_num) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 16) (yLo := 27 / 4) (q := 1514 / 1024) (r := 1518 / 1024) (by norm_num) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 16) (yLo := 37 / 4) (q := 1760 / 1024) (r := 1761 / 1024) (by norm_num) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 16) (yLo := 25 / 2) (q := 2045 / 1024) (r := 2046 / 1024) (by norm_num) (by norm_num) (by norm_num) 10 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 16) (yLo := 67 / 4) (q := 2378 / 1024) (r := 2379 / 1024) (by norm_num) (by norm_num) (by norm_num) 11 (by norm_num) (by norm_num) (by norm_num)
  · have hchk : r16TailCheck u = true := List.all_eq_true.mp r16TailCheck_all u (List.mem_range.mpr hu)
    unfold r16TailCheck at hchk
    simp only [h12, ↓reduceIte] at hchk
    rcases of_decide_eq_true hchk with ⟨_, heq, hq_lt, hsq, hy20⟩
    have h := theta3_le_nat_tail (cNat := 16) (qNum := r16Num u - 1) (u := u) (by decide) hsq hy20 hq_lt
    rwa [← heq] at h

private def fZ16 (u : Nat) : Rat := (r16Num u : Rat) / 1024
private def fP16 (u : Nat) : Rat := ((r16Num u - 1024 : Nat) : Rat) / 2048

private theorem exp16_le : Real.exp ((16 : Rat) : ℝ) ≤ ((8886111 : Rat) : ℝ) := by
  simpa using exp_nat_le 16 8886111 (by norm_num)

private theorem chernoffS_16_37_le :
    (8886111 : Rat) * chernoffS fZ16 fP16 37 ≤
      (201078662826711775547620500386223262099697 : Rat) := by
  have hS : chernoffS fZ16 fP16 37 ≤ (chernoffSNatR r16Num 37 : Rat) / 2048 :=
    chernoffS_le_natR r16Num 37
  have hNat : 8886111 * chernoffSNatR r16Num 37 ≤
      2048 * 201078662826711775547620500386223262099697 := by decide
  have hNatQ : ((8886111 * chernoffSNatR r16Num 37 : Nat) : Rat) ≤
      ((2048 * 201078662826711775547620500386223262099697 : Nat) : Rat) := by exact_mod_cast hNat
  push_cast at hNatQ
  linarith

def chernoffSpec_38 : ChernoffSpec 38 where
  c := 16
  hc_pos := by decide
  fZ := fZ16
  fP := fP16
  hfZ_nn := fun u => by unfold fZ16; positivity
  hfP_nn := fun u => by unfold fP16; positivity
  hfZ := fun u hu => r16_spec u hu
  hfP := fun u hu => by
    have h := r16_spec u hu
    have hge := r16_ge_1024 u
    have hsub : ((r16Num u - 1024 : Nat) : ℝ) = (r16Num u : ℝ) - 1024 := by
      simpa using (Nat.cast_sub hge : ((r16Num u - 1024 : Nat) : ℝ) = (r16Num u : ℝ) - (1024 : Nat))
    unfold fP16
    push_cast at h ⊢
    rw [hsub]
    linarith
  nodeUB := 201078662826711775547620500386223262099697
  hnodeUB := by
    have hSnn : (0 : ℝ) ≤ (chernoffS fZ16 fP16 37 : ℝ) := by
      have h1 := chernoffS_ge_one fZ16 fP16 (fun u => by unfold fZ16; positivity)
        (fun u => by unfold fP16; positivity) 37
      have h1R : (1 : ℝ) ≤ (chernoffS fZ16 fP16 37 : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.exp ((16 : Rat) : ℝ) * (chernoffS fZ16 fP16 37 : ℝ) ≤
        ((8886111 : Rat) : ℝ) * (chernoffS fZ16 fP16 37 : ℝ) :=
      mul_le_mul_of_nonneg_right exp16_le hSnn
    have hrat : ((8886111 : Rat) : ℝ) * (chernoffS fZ16 fP16 37 : ℝ) ≤
        ((201078662826711775547620500386223262099697 : Nat) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr chernoffS_16_37_le
      simpa only [Rat.cast_mul, Rat.cast_ofNat, Nat.cast_ofNat] using h'
    exact hmul.trans hrat

def cfg_dim1024_b38_t1880 : BkzConfig := ⟨1024, 38, 1880⟩
def cycleBound_dim1024_b38_t1880 : Nat :=
  167775929491513432358826547169150684940255899470703380257075
def spaceBound_dim1024_b38_t1880 : Nat := 2384250064968

private theorem postInsert_dim1024_b38 :
    postInsertBoundCheck99 1024 1024 38 (2 ^ 544) = true := by
  unfold postInsertBoundCheck99
  simp only [decide_eq_true_eq]
  have hbits : riscvDimensionEntryBits 1024 = 272 := by decide
  rw [hbits]
  norm_num

theorem cert_blich_dim1024_b38_t1880 :
    RiscvPrefixCertificate 1024 (bkzImage cfg_dim1024_b38_t1880)
      cycleBound_dim1024_b38_t1880 spaceBound_dim1024_b38_t1880 46743083552 1 :=
  mkTargetCertBlichGS chernoffSpec_38
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim1024_b38_t1880 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 1024 cfg_dim1024_b38_t1880 spaceBound_dim1024_b38_t1880 46743083552 1
      (by decide) (by decide) (by unfold cfg_dim1024_b38_t1880 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold chernoffSpec_38; decide)
    target_blich_dim1024_beta38_gs
    postInsert_dim1024_b38

#print axioms cert_blich_dim1024_b32_t2660
#print axioms cert_blich_dim1024_b38_t1880

end HermiteSVP.Bkz.Targets
