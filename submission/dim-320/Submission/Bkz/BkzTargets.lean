import Submission.Bkz.BkzCoroutineExecution
import Submission.BkzMath.BkzCECerts

/-!
# Shared Parametric Target Library (`ref-dim-1024-99`, `δ = 99/100`, `θ₃` + Cohn–Elkies)

Pre-instantiates `RiscvPrefixCertificate` for primal BKZ targets (`dim-224, 256, 320, 384, 448`)
on the `dim-1024-99` exact-integer LLL engine combining:
1. Gaussian `θ₃` subtree-size bound `thetaTreeBound99` in `BkzEnumExecution`
2. Self-contained Cohn–Elkies (2003) Laguerre–Gaussian integer-SOS `γ_d` bounds (`gammaBarRatCE`)
Zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

namespace HermiteSVP.Bkz.Targets

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate HermiteSVP.Lll
open HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution
open HermiteSVP.Bkz.CoroutineExecution HermiteSVP.Bkz.Theta3

/-! ## Section 1: Exact `θ₃` Tree Bounds & Closed-Form Cycle/Space Helpers -/

private theorem ceilSqrtNat_le_of_le_sq {n r : Nat} (h : n ≤ r * r) : ceilSqrtNat n ≤ r := by
  unfold ceilSqrtNat; dsimp only
  have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hle : Nat.sqrt n ≤ r := by nlinarith
  split_ifs with heq
  · exact hle
  · by_cases hEq : Nat.sqrt n = r
    · rw [hEq] at heq hsq; omega
    · omega

private theorem ceilDivNat_le_of_le_mul {a b c : Nat} (hb : 0 < b) (h : a ≤ c * b) :
    ceilDivNat a b ≤ c := by
  unfold ceilDivNat
  have hlt : a + b - 1 < b * (c + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm b c]; omega
  have := Nat.div_lt_of_lt_mul hlt
  omega

private theorem ceilDivNat_mono {a₁ a₂ b : Nat} (h : a₁ ≤ a₂) :
    ceilDivNat a₁ b ≤ ceilDivNat a₂ b := by
  unfold ceilDivNat
  exact Nat.div_le_div_right (by omega)

private theorem thetaStepNat_le_of_sq {sNum u r : Nat} (hs : 0 < sNum)
    (h : 64 * 1048576 * 1048576 * 50 ^ u ≤ r * r * (sNum * sNum * 37 ^ u)) :
    thetaStepNat sNum u ≤ r :=
  ceilSqrtNat_le_of_le_sq <|
    ceilDivNat_le_of_le_mul (Nat.mul_pos (Nat.mul_pos hs hs) (pow_pos (by omega) u)) h

private def thetaPairUpper (rTab : Nat → Nat) : Nat → Nat × Nat
  | 0 => (1048576, 1048576)
  | u + 1 =>
    let (ph, ps) := thetaPairUpper rTab u
    let r := rTab (u + 1)
    let ps' := 2 * 1048576 + ps + ceilDivNat (r * (ph + 1048576)) (2 * 1048576)
    let ph' := 2 * 1048576 + ceilDivNat ((1048576 + r) * (ph + 1048576)) 1048576
    (ph', ps')

private theorem thetaPairNat_le_upper (sNum : Nat) (rTab : Nat → Nat) (u : Nat)
    (hr : ∀ k, 1 ≤ k → k ≤ u → thetaStepNat sNum k ≤ rTab k) :
    (thetaPairNat sNum u).1 ≤ (thetaPairUpper rTab u).1 ∧
    (thetaPairNat sNum u).2 ≤ (thetaPairUpper rTab u).2 := by
  induction u with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ u ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun k hk1 hk2 => hr k hk1 (by omega))
    have hru := hr (u + 1) (by omega) le_rfl
    change
      2 * 1048576 + ceilDivNat ((1048576 + thetaStepNat sNum (u + 1)) * ((thetaPairNat sNum u).1 + 1048576)) 1048576 ≤
        2 * 1048576 + ceilDivNat ((1048576 + rTab (u + 1)) * ((thetaPairUpper rTab u).1 + 1048576)) 1048576 ∧
      2 * 1048576 + (thetaPairNat sNum u).2 + ceilDivNat (thetaStepNat sNum (u + 1) * ((thetaPairNat sNum u).1 + 1048576)) (2 * 1048576) ≤
        2 * 1048576 + (thetaPairUpper rTab u).2 + ceilDivNat (rTab (u + 1) * ((thetaPairUpper rTab u).1 + 1048576)) (2 * 1048576)
    constructor
    · exact Nat.add_le_add_left (ceilDivNat_mono (Nat.mul_le_mul (by omega) (by omega))) _
    · exact Nat.add_le_add (by omega) (ceilDivNat_mono (Nat.mul_le_mul hru (by omega)))

private theorem thetaTreeBound99_le_of_cert (beta sNum expUB psiUB bound : Nat)
    (hs : bestSNum beta = sNum)
    (rTab : Nat → Nat)
    (hr : ∀ k, 1 ≤ k → k ≤ beta - 1 → thetaStepNat sNum k ≤ rTab k)
    (hexp : expPiSqNat sNum ≤ expUB)
    (hpsi : (thetaPairUpper rTab (beta - 1)).2 ≤ psiUB)
    (hfin : ceilDivNat (expUB * psiUB) (1048576 * 1048576) ≤ bound) :
    thetaTreeBound99 beta ≤ bound := by
  have hp : (thetaPairNat sNum (beta - 1)).2 ≤ psiUB :=
    (thetaPairNat_le_upper sNum rTab (beta - 1) hr).2.trans hpsi
  have h1 : ceilDivNat (expPiSqNat sNum * (thetaPairNat sNum (beta - 1)).2) (1048576 * 1048576) ≤
      ceilDivNat (expUB * psiUB) (1048576 * 1048576) :=
    ceilDivNat_mono (Nat.mul_le_mul hexp hp)
  have hdef : thetaTreeBound99 beta =
      ceilDivNat (expPiSqNat (bestSNum beta) * (thetaPairNat (bestSNum beta) (beta - 1)).2) (1048576 * 1048576) := rfl
  rw [hdef, hs]
  exact h1.trans hfin

private def stepTab13 : Nat → Nat
  | 1 => 750120 | 2 => 871997 | 3 => 1013676 | 4 => 1178374 | 5 => 1369832
  | 6 => 1592398 | 7 => 1851125 | 8 => 2151889 | 9 => 2501520 | 10 => 2907957
  | 11 => 3380432 | 12 => 3929672 | 13 => 4568151 | 14 => 5310367 | 15 => 6173176
  | 16 => 7176172 | 17 => 8342130 | 18 => 9697529 | 19 => 11273149 | 20 => 13104769
  | 21 => 15233984 | 22 => 17709147 | 23 => 20586465 | _ => 0

private def stepTab17 : Nat → Nat
  | 1 => 573622 | 2 => 666821 | 3 => 775164 | 4 => 901110 | 5 => 1047519
  | 6 => 1217716 | 7 => 1415566 | 8 => 1645562 | 9 => 1912927 | 10 => 2223732
  | 11 => 2585036 | 12 => 3005043 | 13 => 3493292 | 14 => 4060869 | 15 => 4720664
  | 16 => 5487661 | 17 => 6379276 | 18 => 7415758 | 19 => 8620643 | 20 => 10021294
  | 21 => 11649518 | 22 => 13542289 | 23 => 15742591 | 24 => 18300390 | 25 => 21273772
  | 26 => 24730257 | 27 => 28748340 | 28 => 33419266 | 29 => 38849108 | 30 => 45161170
  | 31 => 52498794 | 32 => 61028608 | 33 => 70944316 | 34 => 82471092 | 35 => 95870697
  | _ => 0

private theorem checkStepTab (sNum : Nat) (hs : 0 < sNum) (rTab : Nat → Nat) :
    ∀ u, (∀ k < u, 64 * 1048576 * 1048576 * 50 ^ (k + 1) ≤
      rTab (k + 1) * rTab (k + 1) * (sNum * sNum * 37 ^ (k + 1))) →
    ∀ k, 1 ≤ k → k ≤ u → thetaStepNat sNum k ≤ rTab k := by
  intro u h k hk1 hk2
  have hlt : k - 1 < u := by omega
  have hkq : k - 1 + 1 = k := by omega
  have h1 := h (k - 1) hlt
  rw [hkq] at h1
  exact thetaStepNat_le_of_sq hs h1

theorem thetaTreeBound99_24_le :
    thetaTreeBound99 24 ≤ 269647537881750110764 :=
  thetaTreeBound99_le_of_cert 24 13 4201522795 ((thetaPairUpper stepTab13 23).2) 269647537881750110764
    rfl stepTab13 (checkStepTab 13 (by omega) stepTab13 23 (by decide)) (by decide) le_rfl (by decide)

theorem thetaTreeBound99_36_le :
    thetaTreeBound99 36 ≤ 29823902159003179801103707580881966126441 :=
  thetaTreeBound99_le_of_cert 36 17 1519193774870 ((thetaPairUpper stepTab17 35).2) 29823902159003179801103707580881966126441
    rfl stepTab17 (checkStepTab 17 (by omega) stepTab17 35 (by decide)) (by decide) le_rfl (by decide)

def exactCyclesUpper (cfg : BkzConfig) (treeUB : Nat) : Nat :=
  let coreHi := 103509136716849086601379600387
  let enumB := blk03CyclesBound cfg + blk04CyclesBound cfg + enumNodeCycles cfg * treeUB + 64
  let posStep := enumB + insertCyclesCap cfg + coreHi + 64
  let tourB := (cfg.maxDim - 1) * posStep + 20
  coreHi + 38 + cfg.tours * tourB + 300002

theorem bkzTotalCyclesCap_le_exact (cfg : BkzConfig) (treeUB : Nat)
    (htree : thetaTreeBound99 cfg.beta ≤ treeUB) :
    bkzTotalCyclesCap cfg ≤ exactCyclesUpper cfg treeUB := by
  have hcore : CellRiscv64.coreBudget ≤ 103509136716849086601379600387 :=
    le_trans (Nat.le_add_right _ 300000) CellRiscv64.final_room
  unfold bkzTotalCyclesCap tourCap posStepCap enumCyclesBound exactCyclesUpper
  dsimp only
  generalize CellRiscv64.coreBudget = cb at hcore ⊢
  have h1 : enumNodeCycles cfg * thetaTreeBound99 cfg.beta ≤ enumNodeCycles cfg * treeUB :=
    Nat.mul_le_mul_left _ htree
  have h2 :
      blk03CyclesBound cfg + blk04CyclesBound cfg +
        enumNodeCycles cfg * thetaTreeBound99 cfg.beta + 64 +
        insertCyclesCap cfg + cb + 64 ≤
      blk03CyclesBound cfg + blk04CyclesBound cfg +
        enumNodeCycles cfg * treeUB + 64 +
        insertCyclesCap cfg + 103509136716849086601379600387 + 64 := by omega
  have h3 := Nat.mul_le_mul_left (cfg.maxDim - 1) h2
  have h4 := Nat.mul_le_mul_left cfg.tours (Nat.add_le_add_right h3 20)
  omega

private theorem mkSpaceOk (maxDim : Nat) (cfg : BkzConfig) (S a b : Nat)
    (h1 : maxDim ≤ 1024) (h2 : maxDim ≤ cfg.maxDim) (h3 : cfg.valid)
    (h4 : outputLimbs maxDim a b ≤ 9)
    (h5 : 33 * WORD_BITS + 8 * (21592 + inputBytes maxDim maxDim + outputBytes maxDim maxDim a b) +
          8 * totalScratchBytes cfg + 8 ≤ S)
    (h6 : S < 2 ^ 60) : BkzSpaceOk maxDim cfg S a b :=
  ⟨h1, h2, h3, h4, by unfold fixedSpaceBits; rw [bkzImage_byteSize]; exact h5, h6⟩

private theorem mkTargetCertCE {maxDim cycleBound spaceBound gammaNum gammaDen treeUB : Nat}
    {cfg : BkzConfig}
    (hdim : SupportedDimension maxDim)
    (hcyc : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES)
    (hmult : 0 < gammaNum ∧ 0 < gammaDen)
    (hs : BkzSpaceOk maxDim cfg spaceBound gammaNum gammaDen)
    (hβ2 : 2 ≤ cfg.beta) (hβ36 : cfg.beta ≤ 36)
    (htours1 : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    (htree : thetaTreeBound99 cfg.beta ≤ treeUB)
    (hW : exactCyclesUpper cfg treeUB ≤ cycleBound)
    (hgamma : ∀ j, 1 ≤ j → j ≤ maxDim →
      bkzHermiteBound gammaBarRatCE (99 / 100) j cfg.beta cfg.tours ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (hpost : postInsertBoundCheck99 maxDim maxDim cfg.beta (2 ^ 272) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate_gen hdim hcyc hmult hs hβ2 hβ36 htours1 htours_lt
    ((bkzTotalCyclesCap_le_exact cfg treeUB htree).trans hW)
    (fun _ hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_ce hkn hβ36 htours1 gammaNum gammaDen hgamma bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99_mono_k hj hpost)

/-! ## Section 2: `θ₃` + Cohn–Elkies High-Dimension Flagships (`dim-224..448`) -/

def cfg_dim224_b24_t4100 : BkzConfig := ⟨224, 24, 4100⟩
def cycleBound_dim224_b24_t4100 : Nat := 2862548100930560107919687640375116327
def spaceBound_dim224_b24_t4100 : Nat := 1199997549952

theorem cert_ce_dim224_b24_t4100 :
    RiscvPrefixCertificate 224 (bkzImage cfg_dim224_b24_t4100)
      cycleBound_dim224_b24_t4100 spaceBound_dim224_b24_t4100 864 1 :=
  mkTargetCertCE (treeUB := 269647537881750110764)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim224_b24_t4100 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 224 cfg_dim224_b24_t4100 spaceBound_dim224_b24_t4100 864 1
      (by decide) (by decide) (by unfold cfg_dim224_b24_t4100 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    thetaTreeBound99_24_le (by decide)
    target_ce_dim224_beta24 (by decide)

def cfg_dim256_b24_t6379 : BkzConfig := ⟨256, 24, 6379⟩
def cycleBound_dim256_b24_t6379 : Nat := 6597547701394918403804090040442918072
def spaceBound_dim256_b24_t6379 : Nat := 1200042989184

theorem cert_ce_dim256_b24_t6379 :
    RiscvPrefixCertificate 256 (bkzImage cfg_dim256_b24_t6379)
      cycleBound_dim256_b24_t6379 spaceBound_dim256_b24_t6379 2256 1 :=
  mkTargetCertCE (treeUB := 269647537881750110764)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim256_b24_t6379 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 256 cfg_dim256_b24_t6379 spaceBound_dim256_b24_t6379 2256 1
      (by decide) (by decide) (by unfold cfg_dim256_b24_t6379 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    thetaTreeBound99_24_le (by decide)
    target_ce_dim256_beta24 (by decide)

def cfg_dim256_b36_t4196 : BkzConfig := ⟨256, 36, 4196⟩
def cycleBound_dim256_b36_t4196 : Nat := 678959601809502639752403816631086334174301091147347140767
def spaceBound_dim256_b36_t4196 : Nat := 1200480535680

theorem cert_ce_dim256_b36_t4196 :
    RiscvPrefixCertificate 256 (bkzImage cfg_dim256_b36_t4196)
      cycleBound_dim256_b36_t4196 spaceBound_dim256_b36_t4196 483 1 :=
  mkTargetCertCE (treeUB := 29823902159003179801103707580881966126441)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim256_b36_t4196 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 256 cfg_dim256_b36_t4196 spaceBound_dim256_b36_t4196 483 1
      (by decide) (by decide) (by unfold cfg_dim256_b36_t4196 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    thetaTreeBound99_36_le (by decide)
    target_ce_dim256_beta36 (by decide)

def cfg_dim320_b36_t7000 : BkzConfig := ⟨320, 36, 7000⟩
def cycleBound_dim320_b36_t7000 : Nat := 2212692656512066018681962190693294117185952293155862991427
def spaceBound_dim320_b36_t7000 : Nat := 1200676866688

theorem cert_ce_dim320_b36_t7000 :
    RiscvPrefixCertificate 320 (bkzImage cfg_dim320_b36_t7000)
      cycleBound_dim320_b36_t7000 spaceBound_dim320_b36_t7000 2256 1 :=
  mkTargetCertCE (treeUB := 29823902159003179801103707580881966126441)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim320_b36_t7000 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 320 cfg_dim320_b36_t7000 spaceBound_dim320_b36_t7000 2256 1
      (by decide) (by decide) (by unfold cfg_dim320_b36_t7000 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    thetaTreeBound99_36_le (by decide)
    target_ce_dim320_beta36 (by decide)

def cfg_dim384_b36_t10500 : BkzConfig := ⟨384, 36, 10500⟩
def cycleBound_dim384_b36_t10500 : Nat := 5736041265291331724800279803730963644836411389117552892927
def spaceBound_dim384_b36_t10500 : Nat := 1200874270848

theorem cert_ce_dim384_b36_t10500 :
    RiscvPrefixCertificate 384 (bkzImage cfg_dim384_b36_t10500)
      cycleBound_dim384_b36_t10500 spaceBound_dim384_b36_t10500 10566 1 :=
  mkTargetCertCE (treeUB := 29823902159003179801103707580881966126441)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim384_b36_t10500 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 384 cfg_dim384_b36_t10500 spaceBound_dim384_b36_t10500 10566 1
      (by decide) (by decide) (by unfold cfg_dim384_b36_t10500 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    thetaTreeBound99_36_le (by decide)
    target_ce_dim384_beta36 (by decide)

def cfg_dim448_b36_t15000 : BkzConfig := ⟨448, 36, 15000⟩
def cycleBound_dim448_b36_t15000 : Nat := 13013515208833687944461536804532469969433835948600219815427
def spaceBound_dim448_b36_t15000 : Nat := 1201085548160

theorem cert_ce_dim448_b36_t15000 :
    RiscvPrefixCertificate 448 (bkzImage cfg_dim448_b36_t15000)
      cycleBound_dim448_b36_t15000 spaceBound_dim448_b36_t15000 49490 1 :=
  mkTargetCertCE (treeUB := 29823902159003179801103707580881966126441)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim448_b36_t15000 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 448 cfg_dim448_b36_t15000 spaceBound_dim448_b36_t15000 49490 1
      (by decide) (by decide) (by unfold cfg_dim448_b36_t15000 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    thetaTreeBound99_36_le (by decide)
    target_ce_dim448_beta36 (by decide)

#print axioms cert_ce_dim224_b24_t4100
#print axioms cert_ce_dim256_b24_t6379
#print axioms cert_ce_dim256_b36_t4196
#print axioms cert_ce_dim320_b36_t7000
#print axioms cert_ce_dim384_b36_t10500
#print axioms cert_ce_dim448_b36_t15000

end HermiteSVP.Bkz.Targets
