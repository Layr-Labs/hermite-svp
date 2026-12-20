import Submission.Bkz.BkzCoroutineExecution
import Submission.BkzMath.Blichfeldt
import Submission.BkzMath.CohnElkiesBounds

/-!
# Parametric Target Library for `dim-128` (`ref-dim-512-99`, native `δ = 99/100`)

Instantiates `RiscvPrefixCertificate` for `dim-128` Deterministic Primal BKZ with block sizes
`β ∈ {24, 28, 32, 36, 40, 44, 48}` using:
- Exact Cohn–Elkies sphere-packing Hermite bounds (`CohnElkiesBounds.lean`),
- Exact Gauss–Seidel vector iteration (`gsIterList`),
- Per-index Hadamard–LLL determinant limb bounds (`detLimbAt 128 j ≤ 413`),
- Per-position weighted Poisson-`θ₃` Chernoff tree bounds (`chernoffTS`),
- Native `< 2^144` post-insertion entry bound via `postInsertBoundCheck99Geom 128 128 β (2^144) = true`,
- Strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.Targets

open scoped BigOperators
open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate HermiteSVP.Lll
open HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution
open HermiteSVP.Bkz.CoroutineExecution HermiteSVP.Bkz.Chernoff

/-! ## Section 1: Pure-`Nat` Weighted Chernoff Evaluator & Per-Position Cycle Upper Bound -/

/-- Closed-form per-position step bound using `CellRiscv64.coreBudget ≤ 126985138470697067965779971`. -/
def exactPosStepAt (cfg : BkzConfig) (treeUB : Nat → Nat) (pos : Nat) : Nat :=
  let coreHi := 126985138470697067965779971
  enumCyclesBoundAt cfg (treeUB pos) + insertCyclesCap cfg + coreHi + 64

/-- Closed-form total cycle upper bound over all `cfg.maxDim - 1` positions and `cfg.tours` tours. -/
def exactCyclesUpperAt (cfg : BkzConfig) (treeUB : Nat → Nat) : Nat :=
  let coreHi := 126985138470697067965779971
  let tourB := ((List.range (cfg.maxDim - 1)).map (exactPosStepAt cfg treeUB)).sum + 20
  coreHi + 38 + cfg.tours * tourB + 300002

private theorem sum_range_posStep_le (cfg : BkzConfig) (treeUB : Nat → Nat) :
    ∀ m : Nat,
      (∑ pos ∈ Finset.range m, posStepCapAt cfg (treeUB pos)) ≤
        ((List.range m).map (exactPosStepAt cfg treeUB)).sum
  | 0 => by simp
  | m + 1 => by
      have ih := sum_range_posStep_le cfg treeUB m
      have hcore : CellRiscv64.coreBudget ≤ 126985138470697067965779971 :=
        le_trans (Nat.le_add_right _ 300000) CellRiscv64.final_room
      have hpos : posStepCapAt cfg (treeUB m) ≤ exactPosStepAt cfg treeUB m := by
        unfold posStepCapAt exactPosStepAt; dsimp only; omega
      rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      omega

theorem bkzTotalCyclesCapAt_le_exact (cfg : BkzConfig) (treeUB : Nat → Nat) :
    bkzTotalCyclesCapAt cfg treeUB ≤ exactCyclesUpperAt cfg treeUB := by
  have hcore : CellRiscv64.coreBudget ≤ 126985138470697067965779971 :=
    le_trans (Nat.le_add_right _ 300000) CellRiscv64.final_room
  have htour : tourCapAt cfg treeUB ≤
      ((List.range (cfg.maxDim - 1)).map (exactPosStepAt cfg treeUB)).sum + 20 := by
    unfold tourCapAt
    exact Nat.add_le_add_right (sum_range_posStep_le cfg treeUB (cfg.maxDim - 1)) 20
  unfold bkzTotalCyclesCapAt exactCyclesUpperAt
  dsimp only
  have hmul := Nat.mul_le_mul_left cfg.tours htour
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

def chernoffTHNat (cfg : BkzConfig) (pos stop : Nat) (r : Nat → Nat) : Nat → Nat
  | 0 => enumLeaf0Cycles cfg pos stop
  | u + 1 =>
      enumZigPreCycles cfg pos stop (u + 1) + enumPruneCycles cfg pos stop (u + 1) +
        (r (u + 1) * (enumZigAccCycles cfg pos stop (u + 1) + chernoffTHNat cfg pos stop r u) + 1023) / 1024

def chernoffTSNat (cfg : BkzConfig) (pos stop : Nat) (r : Nat → Nat) : Nat → Nat
  | 0 => 6
  | u + 1 =>
      enumSymPreCycles cfg pos stop (u + 1) + enumPruneCycles cfg pos stop (u + 1) +
        chernoffTSNat cfg pos stop r u +
        ((r (u + 1) - 1024) * (enumSymAccCycles cfg pos stop (u + 1) + chernoffTHNat cfg pos stop r u) + 2047) / 2048

private theorem chernoffTH_le_nat (cfg : BkzConfig) (pos stop : Nat) (r : Nat → Nat) :
    ∀ u, chernoffTH cfg pos stop (fun k => (r k : Rat) / 1024) u ≤
      (chernoffTHNat cfg pos stop r u : Rat)
  | 0 => by simp [chernoffTH, chernoffTHNat]
  | u + 1 => by
      unfold chernoffTH chernoffTHNat
      have ih := chernoffTH_le_nat cfg pos stop r u
      have hmul : ((r (u + 1) : Rat) / 1024) *
          ((enumZigAccCycles cfg pos stop (u + 1) : Rat) +
            chernoffTH cfg pos stop (fun k => (r k : Rat) / 1024) u) ≤
          ((r (u + 1) : Rat) / 1024) *
          ((enumZigAccCycles cfg pos stop (u + 1) : Rat) + (chernoffTHNat cfg pos stop r u : Rat)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hdiv : r (u + 1) * (enumZigAccCycles cfg pos stop (u + 1) + chernoffTHNat cfg pos stop r u) ≤
          1024 * ((r (u + 1) * (enumZigAccCycles cfg pos stop (u + 1) + chernoffTHNat cfg pos stop r u) + 1023) / 1024) := by
        omega
      have hdivQ : ((r (u + 1) * (enumZigAccCycles cfg pos stop (u + 1) + chernoffTHNat cfg pos stop r u) : Nat) : Rat) ≤
          ((1024 * ((r (u + 1) * (enumZigAccCycles cfg pos stop (u + 1) + chernoffTHNat cfg pos stop r u) + 1023) / 1024) : Nat) : Rat) := by
        exact_mod_cast hdiv
      push_cast at hdivQ ⊢
      linarith

private theorem chernoffTS_le_nat (cfg : BkzConfig) (pos stop : Nat) (r : Nat → Nat) :
    ∀ u, chernoffTS cfg pos stop (fun k => (r k : Rat) / 1024)
        (fun k => ((r k - 1024 : Nat) : Rat) / 2048) u ≤
      (chernoffTSNat cfg pos stop r u : Rat)
  | 0 => by simp [chernoffTS, chernoffTSNat]
  | u + 1 => by
      unfold chernoffTS chernoffTSNat
      have ihS := chernoffTS_le_nat cfg pos stop r u
      have ihH := chernoffTH_le_nat cfg pos stop r u
      have hmul : (((r (u + 1) - 1024 : Nat) : Rat) / 2048) *
          ((enumSymAccCycles cfg pos stop (u + 1) : Rat) +
            chernoffTH cfg pos stop (fun k => (r k : Rat) / 1024) u) ≤
          (((r (u + 1) - 1024 : Nat) : Rat) / 2048) *
          ((enumSymAccCycles cfg pos stop (u + 1) : Rat) + (chernoffTHNat cfg pos stop r u : Rat)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hdiv : (r (u + 1) - 1024) * (enumSymAccCycles cfg pos stop (u + 1) + chernoffTHNat cfg pos stop r u) ≤
          2048 * (((r (u + 1) - 1024) * (enumSymAccCycles cfg pos stop (u + 1) + chernoffTHNat cfg pos stop r u) + 2047) / 2048) := by
        omega
      have hdivQ : (((r (u + 1) - 1024) * (enumSymAccCycles cfg pos stop (u + 1) + chernoffTHNat cfg pos stop r u) : Nat) : Rat) ≤
          ((2048 * (((r (u + 1) - 1024) * (enumSymAccCycles cfg pos stop (u + 1) + chernoffTHNat cfg pos stop r u) + 2047) / 2048) : Nat) : Rat) := by
        exact_mod_cast hdiv
      push_cast at hdivQ ⊢
      linarith

def chernoffTreeUB (cfg : BkzConfig) (expHi : Nat) (r : Nat → Nat) (j : Nat) : Nat :=
  let stop := min (j + cfg.beta) cfg.maxDim
  expHi * chernoffTSNat cfg j stop r (stop - j - 1)

private theorem chernoffTS_nonneg_local (cfg : BkzConfig) (pos stop : Nat) (fZ fP : Nat → Rat)
    (hfZ : ∀ u, 0 ≤ fZ u) (hfP : ∀ u, 0 ≤ fP u) :
    ∀ u, 0 ≤ chernoffTS cfg pos stop fZ fP u
  | 0 => by simp [chernoffTS]
  | u + 1 => by
      unfold chernoffTS
      have hH := chernoffTH_nonneg cfg pos stop fZ hfZ u
      have hS := chernoffTS_nonneg_local cfg pos stop fZ fP hfZ hfP u
      have hmul : 0 ≤ fP (u + 1) * ((enumSymAccCycles cfg pos stop (u + 1) : Rat) + chernoffTH cfg pos stop fZ u) :=
        mul_nonneg (hfP (u + 1)) (add_nonneg (Nat.cast_nonneg _) hH)
      linarith

private theorem chernoffTreeUB_spec (cfg : BkzConfig) (c : Rat) (expHi : Nat) (r : Nat → Nat)
    (hexp : Real.exp (c : ℝ) ≤ (expHi : ℝ)) (j : Nat) :
    Real.exp (c : ℝ) *
      (chernoffTS cfg j (min (j + cfg.beta) cfg.maxDim)
        (fun k => (r k : Rat) / 1024)
        (fun k => ((r k - 1024 : Nat) : Rat) / 2048)
        (min (j + cfg.beta) cfg.maxDim - j - 1) : ℝ) ≤
      (chernoffTreeUB cfg expHi r j : ℝ) := by
  have hts_nn : (0 : ℝ) ≤
      (chernoffTS cfg j (min (j + cfg.beta) cfg.maxDim)
        (fun k => (r k : Rat) / 1024)
        (fun k => ((r k - 1024 : Nat) : Rat) / 2048)
        (min (j + cfg.beta) cfg.maxDim - j - 1) : ℝ) := by
    have hnn := chernoffTS_nonneg_local cfg j (min (j + cfg.beta) cfg.maxDim)
      (fun k => (r k : Rat) / 1024) (fun k => ((r k - 1024 : Nat) : Rat) / 2048)
      (fun _ => by positivity) (fun _ => by positivity) (min (j + cfg.beta) cfg.maxDim - j - 1)
    exact_mod_cast hnn
  have hts_le :
      (chernoffTS cfg j (min (j + cfg.beta) cfg.maxDim)
        (fun k => (r k : Rat) / 1024)
        (fun k => ((r k - 1024 : Nat) : Rat) / 2048)
        (min (j + cfg.beta) cfg.maxDim - j - 1) : ℝ) ≤
      (chernoffTSNat cfg j (min (j + cfg.beta) cfg.maxDim) r
        (min (j + cfg.beta) cfg.maxDim - j - 1) : ℝ) := by
    have h := chernoffTS_le_nat cfg j (min (j + cfg.beta) cfg.maxDim) r
      (min (j + cfg.beta) cfg.maxDim - j - 1)
    exact_mod_cast h
  have hmul1 := mul_le_mul_of_nonneg_right hexp hts_nn
  have hmul2 := mul_le_mul_of_nonneg_left hts_le (Nat.cast_nonneg expHi)
  have hcast : ((expHi : ℝ) * (chernoffTSNat cfg j (min (j + cfg.beta) cfg.maxDim) r
      (min (j + cfg.beta) cfg.maxDim - j - 1) : ℝ)) =
      (chernoffTreeUB cfg expHi r j : ℝ) := by
    unfold chernoffTreeUB; push_cast; rfl
  exact (hmul1.trans hmul2).trans_eq hcast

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
    (h1 : maxDim ≤ 128) (h1b : cfg.maxDim ≤ 128) (h2 : maxDim ≤ cfg.maxDim) (h3 : cfg.valid)
    (h4 : outputLimbs maxDim a b ≤ 9)
    (h5 : 33 * WORD_BITS + 8 * (21592 + inputBytes maxDim maxDim + outputBytes maxDim maxDim a b) +
          8 * totalScratchBytes cfg + 8 ≤ S)
    (h6 : S < 2 ^ 60) : BkzSpaceOk maxDim cfg S a b :=
  ⟨h1, h1b, h2, h3, h4, by unfold fixedSpaceBits; rw [bkzImage_byteSize]; exact h5, h6⟩

private theorem mkTargetCertCEGSVec {maxDim cycleBound spaceBound gammaNum gammaDen : Nat}
    {cfg : BkzConfig} (ch : ChernoffSpec cfg.beta) (treeUB : Nat → Nat)
    (htreeUB : ∀ j < cfg.maxDim - 1,
      Real.exp (ch.c : ℝ) *
        (chernoffTS cfg j (min (j + cfg.beta) cfg.maxDim) ch.fZ ch.fP
          (min (j + cfg.beta) cfg.maxDim - j - 1) : ℝ) ≤ (treeUB j : ℝ))
    (hdim : SupportedDimension maxDim)
    (hcyc : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES)
    (hmult : 0 < gammaNum ∧ 0 < gammaDen)
    (hs : BkzSpaceOk maxDim cfg spaceBound gammaNum gammaDen)
    (hβ2 : 2 ≤ cfg.beta) (hβ49 : cfg.beta ≤ 49)
    (htours1 : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    (hW : exactCyclesUpperAt cfg treeUB ≤ cycleBound)
    (hdim1 : gammaDen ≤ gammaNum)
    (hsmall : gammaBarRatCE cfg.beta ≤ ((gammaNum : Rat) / (gammaDen : Rat)) ^ 2)
    (m p : Nat) (hm : 0 < m) (xHiNum : Nat)
    (hvec : (gsIterList maxDim cfg.beta 2525888 lnGbCENat cfg.tours).getD 1 0 ≤ 512 * xHiNum)
    (hx_le : (xHiNum : Rat) / 65536 ≤ ((2 ^ p : Nat) : Rat))
    (hexp_le : expUpperRat m p ((xHiNum : Rat) / 65536) ≤ (gammaNum : Rat) / (gammaDen : Rat))
    (hpost : postInsertBoundCheck99Geom maxDim maxDim cfg.beta (2 ^ 144) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate_gen hdim hcyc hmult hs ch treeUB htreeUB hβ2 (by omega) htours1 htours_lt
    ((bkzTotalCyclesCapAt_le_exact cfg treeUB).trans hW)
    (fun _hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_ce_gs_vec_mono hkn hβ49 htours1 gammaNum gammaDen hmult.2
        hdim1 hsmall m p hm xHiNum hvec hx_le hexp_le bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99Geom_mono_k hj hpost)

/-! ## Section 2: Tightened Poisson-`θ₃` Table (`c = 20`) -/

private def r20Num : Nat → Nat
  | 0 => 1025 | 1 => 1025 | 2 => 1025 | 3 => 1025 | 4 => 1030 | 5 => 1049 | 6 => 1105 | 7 => 1209
  | 8 => 1366 | 9 => 1577 | 10 => 1830 | 11 => 2128 | 12 => 2473 | 13 => 2875 | 14 => 3341 | 15 => 3884
  | 16 => 4515 | 17 => 5248 | 18 => 6101 | 19 => 7092 | 20 => 8244 | 21 => 9583 | 22 => 11140 | 23 => 12949
  | 24 => 15053 | 25 => 17498 | 26 => 20341 | 27 => 23646 | 28 => 27488 | 29 => 31954 | 30 => 37145 | 31 => 43180
  | 32 => 50196 | 33 => 58351 | 34 => 67831 | 35 => 78852 | 36 => 91663 | 37 => 106556 | 38 => 123869 | 39 => 143995
  | 40 => 167390 | 41 => 194587 | 42 => 226202 | 43 => 262954 | 44 => 305678 | 45 => 355343 | 46 => 413078 | 47 => 480193
  | _ => 1024

private def r20TailCheck (u : Nat) : Bool :=
  if u < 13 then true
  else
    let q := r20Num u - 1
    decide (1024 ≤ r20Num u ∧ r20Num u = q + 1 ∧ q ≤ 10000000 ∧
      3141593 * 1048576 * 50 ^ u ≤ 1000000 * 20 * q ^ 2 * 37 ^ u ∧
      20 * 10000 * 20 * 37 ^ u ≤ 98696 * 50 ^ u)

private theorem r20TailCheck_all : (List.range 48).all r20TailCheck = true := by decide

private theorem r20_ge_1024 (u : Nat) : 1024 ≤ r20Num u := by
  by_cases h : u < 48
  · have : (List.range 48).all (fun k => decide (1024 ≤ r20Num k)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp this u (List.mem_range.mpr h))
  · have : r20Num u = 1024 := by
      unfold r20Num; split <;> first | omega | rfl
    omega

private theorem r20_spec (u : Nat) (hu : u < 48) :
    theta3 (((20 : Rat) : ℝ) * (((37 : ℝ) / 50) ^ u)) ≤ (((r20Num u : Rat) / 1024 : Rat) : ℝ) := by
  by_cases hT : u < 13
  · interval_cases u
    · exact theta3_le_rat_large (c := 20) (aLo := 20 / 1) (r := 1025 / 1024) (by norm_num) (by norm_num) 0 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 947 / 64) (r := 1025 / 1024) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 2803 / 256) (r := 1025 / 1024) (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 1037 / 128) (r := 1025 / 1024) (by norm_num) (by norm_num) 3 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 1535 / 256) (r := 1030 / 1024) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 71 / 16) (r := 1049 / 1024) (by norm_num) (by norm_num) 5 (by norm_num) (by norm_num)
    · exact theta3_le_rat_large (c := 20) (aLo := 105 / 32) (r := 1105 / 1024) (by norm_num) (by norm_num) 6 (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 4 / 1) (q := 1165 / 1024) (r := 1209 / 1024) (by norm_num) (by norm_num) (by norm_num) 7 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 87 / 16) (q := 677 / 512) (r := 1366 / 1024) (by norm_num) (by norm_num) (by norm_num) 8 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 59 / 8) (q := 787 / 512) (r := 1577 / 1024) (by norm_num) (by norm_num) (by norm_num) 9 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 10 / 1) (q := 1829 / 1024) (r := 1830 / 1024) (by norm_num) (by norm_num) (by norm_num) 10 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 27 / 2) (q := 2127 / 1024) (r := 2128 / 1024) (by norm_num) (by norm_num) (by norm_num) 11 (by norm_num) (by norm_num) (by norm_num)
    · exact theta3_le_rat_small (c := 20) (yLo := 73 / 4) (q := 309 / 128) (r := 2473 / 1024) (by norm_num) (by norm_num) (by norm_num) 12 (by norm_num) (by norm_num) (by norm_num)
  · have hchk := List.all_eq_true.mp r20TailCheck_all u (List.mem_range.mpr hu)
    unfold r20TailCheck at hchk
    simp only [hT, ↓reduceIte] at hchk
    rcases of_decide_eq_true hchk with ⟨_, hq1, hq_lt, hsq, hy20⟩
    have hth := theta3_le_nat_tail (cNat := 20) (qNum := r20Num u - 1) (u := u) (by decide) hsq hy20 hq_lt
    rwa [← hq1] at hth

private def fZ20 (u : Nat) : Rat := (r20Num u : Rat) / 1024
private def fP20 (u : Nat) : Rat := ((r20Num u - 1024 : Nat) : Rat) / 2048

private theorem exp20_le : Real.exp ((20 : Rat) : ℝ) ≤ ((485165196 : Rat) : ℝ) := by
  simpa using exp_nat_le 20 485165196 (by norm_num)

private def mkChernoffSpec20 (beta : Nat) (hβ : beta ≤ 48) : ChernoffSpec beta where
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
  nodeUB := 485165196 * chernoffSNatR r20Num (beta - 1)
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
    have hQ : (485165196 : Rat) * chernoffS fZ20 fP20 (beta - 1) ≤
        ((485165196 * chernoffSNatR r20Num (beta - 1) : Nat) : Rat) := by
      have hnn : (0 : Rat) ≤ (chernoffSNatR r20Num (beta - 1) : Rat) := by positivity
      push_cast; linarith
    have hR : ((485165196 : Rat) : ℝ) * (chernoffS fZ20 fP20 (beta - 1) : ℝ) ≤
        ((485165196 * chernoffSNatR r20Num (beta - 1) : Nat) : ℝ) := by
      have h' := (Rat.cast_le (K := ℝ)).mpr hQ
      simpa only [Rat.cast_mul, Rat.cast_natCast] using h'
    exact hmul.trans hR

/-! ## Section 3: Verified `dim-128` Certificate (`b48_t22`) -/

def cfg_dim128_b48_t22 : BkzConfig := ⟨128, 48, 22⟩
def cycleBound_dim128_b48_t22 : Nat := 47187918414675662234694198562009513203240545754396164911438781701395707862573
def spaceBound_dim128_b48_t22 : Nat := 81305151560

theorem cert_ce_dim128_b48_t22 :
    RiscvPrefixCertificate 128 (bkzImage cfg_dim128_b48_t22)
      cycleBound_dim128_b48_t22 spaceBound_dim128_b48_t22 13835 1000 :=
  mkTargetCertCEGSVec (mkChernoffSpec20 48 (by decide))
    (chernoffTreeUB cfg_dim128_b48_t22 485165196 r20Num)
    (fun j _ => chernoffTreeUB_spec cfg_dim128_b48_t22 20 485165196 r20Num (by simpa using exp20_le) j)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim128_b48_t22 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 128 cfg_dim128_b48_t22 spaceBound_dim128_b48_t22 13835 1000
      (by decide) (by decide) (by decide) (by unfold cfg_dim128_b48_t22 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    (by unfold exactCyclesUpperAt exactPosStepAt enumCyclesBoundAt chernoffTreeUB chernoffTSNat chernoffTHNat
          cfg_dim128_b48_t22 r20Num
          blk03CyclesBound blk04CyclesBound insertCyclesCap detLimbBound
          enumLeaf0Cycles enumZigPreCycles enumPruneCycles enumZigAccCycles enumSymPreCycles enumSymAccCycles
          blk07CyclesBoundAt blk07BodyBoundAt blk08CyclesBoundAt blk09CyclesBoundAt
          blk10CyclesBoundAt blk13CyclesBoundAt blk14CyclesBoundAt
          detLimbAt blockLimbAt detBitExp cycleBound_dim128_b48_t22; decide)
    (by omega)
    (by norm_num [cfg_dim128_b48_t22, gammaBarRatCE, gammaBarCENum])
    8 2 (by omega) 172173
    (by decide)
    (by norm_num)
    (by norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial])
    (by decide)

end HermiteSVP.Bkz.Targets
