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

/-- Exact closed-form cycle upper bound using `CellRiscv64.final_room`
(`coreBudget ≤ 805782724422417952356658250755`) and a proven `ChernoffSpec` `nodeUB`. -/
def exactCyclesUpper (cfg : BkzConfig) (nodeUB : Nat) : Nat :=
  let coreHi := 805782724422417952356658250755
  let enumB := blk03CyclesBound cfg + blk04CyclesBound cfg + 3 * enumNodeCycles cfg * nodeUB + 64
  let posStep := enumB + insertCyclesCap cfg + coreHi + 64
  let tourB := (cfg.maxDim - 1) * posStep + 20
  coreHi + 38 + cfg.tours * tourB + 300002

theorem bkzTotalCyclesCapOf_le_exact (cfg : BkzConfig) (nodeUB : Nat) :
    bkzTotalCyclesCapOf cfg nodeUB ≤ exactCyclesUpper cfg nodeUB := by
  have hcore : CellRiscv64.coreBudget ≤ 805782724422417952356658250755 :=
    le_trans (Nat.le_add_right _ 300000) CellRiscv64.final_room
  unfold bkzTotalCyclesCapOf tourCapOf posStepCapOf enumCyclesBoundOf exactCyclesUpper
  dsimp only
  generalize CellRiscv64.coreBudget = cb at hcore ⊢
  have h2 :
      blk03CyclesBound cfg + blk04CyclesBound cfg +
        3 * enumNodeCycles cfg * nodeUB + 64 +
        insertCyclesCap cfg + cb + 64 ≤
      blk03CyclesBound cfg + blk04CyclesBound cfg +
        3 * enumNodeCycles cfg * nodeUB + 64 +
        insertCyclesCap cfg + 805782724422417952356658250755 + 64 := by
    omega
  have h3 := Nat.mul_le_mul_left (cfg.maxDim - 1) h2
  have h4 := Nat.mul_le_mul_left cfg.tours (Nat.add_le_add_right h3 20)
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
  3524442728688321801247561599123975088385926269478377799743712195668311835023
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
  24897098250215884989725118142700367464710300247570698994247771156662759460299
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

end HermiteSVP.Bkz.Targets
