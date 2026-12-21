import Submission.Bkz.BkzCoroutineExecution
import Submission.BkzMath.CohnElkies16
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

namespace HermiteSVP.RiscvChallenge

open HermiteSVP.Lll HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution
open HermiteSVP.Bkz.CoroutineExecution HermiteSVP.Bkz.CohnElkies16

def cfg_dim16_b16_t1 : BkzConfig := ⟨16, 16, 1⟩
def image : Riscv.Image := bkzImage cfg_dim16_b16_t1
def n : Nat := 16
def cycleBound : Nat := 667570171095527445581
def spaceBound : Nat := 5859484480
def gammaNumerator : Nat := 17393637
def gammaDenominator : Nat := 10000000

private theorem levelBranchBound_le_of_lt_sq {α : Rat} {u a b k : Nat}
    (ha : α.num.toNat = a) (hb : α.den = b)
    (hlt_mul : 4 * a ^ u < (k + 1) ^ 2 * b ^ u) :
    levelBranchBound α u ≤ k + 1 := by
  unfold levelBranchBound
  rw [ha, hb]
  have hlt : 4 * a ^ u / b ^ u < (k + 1) * (k + 1) := by
    by_cases h0 : b ^ u = 0
    · rw [h0] at hlt_mul; omega
    · exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h0)).mpr (by simpa [pow_two] using hlt_mul)
  have hsq : Nat.sqrt (4 * a ^ u / b ^ u) < k + 1 := Nat.sqrt_lt.mpr hlt
  omega

private theorem alpha99_num : (((50 / 37 : Rat)).num).toNat = 50 := by norm_num
private theorem alpha99_den : ((50 / 37 : Rat)).den = 37 := by norm_num

private def branchUpper99 : Nat → Nat
  | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 4 | 4 => 4 | 5 => 5 | 6 => 5 | 7 => 6
  | 8 => 7 | 9 => 8 | 10 => 10 | 11 => 11 | 12 => 13 | 13 => 15 | 14 => 17 | 15 => 20
  | _ => 0

private theorem levelBranchBound_99_le (u : Nat) (hu : u < 16) :
    levelBranchBound (50 / 37) u ≤ branchUpper99 u := by
  interval_cases u <;>
    exact levelBranchBound_le_of_lt_sq alpha99_num alpha99_den (by decide)

private def zigzagCostUpper99 : Nat → Nat
  | 0 => 1
  | u + 1 => 2 + branchUpper99 (u + 1) * (zigzagCostUpper99 u + 1)

private def symCostUpper99 : Nat → Nat
  | 0 => 1
  | u + 1 => 2 + symCostUpper99 u + ((branchUpper99 (u + 1) + 1) / 2 - 1) * (zigzagCostUpper99 u + 1)

private theorem zigzagCostNodes_99_le (u : Nat) (hu : u < 16) :
    zigzagCostNodes (50 / 37) u ≤ zigzagCostUpper99 u := by
  induction u with
  | zero => exact le_rfl
  | succ u' ih =>
    simp only [zigzagCostNodes, zigzagCostUpper99]
    have hb := levelBranchBound_99_le (u' + 1) hu
    have hz := ih (by omega)
    have hmul := Nat.mul_le_mul hb (Nat.add_le_add_right hz 1)
    omega

private theorem symCostNodes_99_le (u : Nat) (hu : u < 16) :
    symCostNodes (50 / 37) u ≤ symCostUpper99 u := by
  induction u with
  | zero => exact le_rfl
  | succ u' ih =>
    simp only [symCostNodes, symCostUpper99]
    have hb := levelBranchBound_99_le (u' + 1) hu
    have hhalf : (levelBranchBound (50 / 37) (u' + 1) + 1) / 2 - 1 ≤
        (branchUpper99 (u' + 1) + 1) / 2 - 1 := by omega
    have hz := zigzagCostNodes_99_le u' (by omega)
    have hs := ih (by omega)
    have hmul := Nat.mul_le_mul hhalf (Nat.add_le_add_right hz 1)
    omega

private def posStepUpper (cfg : BkzConfig) (reHi s : Nat) : Nat :=
  blk03CyclesBound cfg + blk04CyclesBound cfg +
    symCostUpper99 (s - 1) * enumNodeCycles cfg + 64 + insertCyclesCap cfg + reHi + 60

private def tourPrefixUpper (cfg : BkzConfig) (reHi k : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => tourPrefixUpper cfg reHi k m + posStepUpper cfg reHi (min cfg.beta (k - m))

private theorem tourPrefixCap_le_upper (cfg : BkzConfig) (reHi : Nat)
    (hre : lllReenterBudget cfg ≤ reHi) (hβ16 : cfg.beta ≤ 16) (k m : Nat) :
    tourPrefixCap cfg k m ≤ tourPrefixUpper cfg reHi k m := by
  induction m with
  | zero => exact le_rfl
  | succ m' ih =>
    simp only [tourPrefixCap, tourPrefixUpper, posStepCapAt, posStepUpper, enumCyclesBoundFor]
    have hs := symCostNodes_99_le (min cfg.beta (k - m') - 1) (by omega)
    have hmul := Nat.mul_le_mul_right (enumNodeCycles cfg) hs
    omega

private theorem coreBudget16_le : CellRiscv64.coreBudget16 ≤ 37654849696707060745 := by decide
private theorem reenter16_le : lllReenterBudget cfg_dim16_b16_t1 ≤ 37654849696703060746 := by decide

private theorem cycleBound_dim16_ge : bkzTotalCyclesCap cfg_dim16_b16_t1 ≤ cycleBound := by
  have hpre := tourPrefixCap_le_upper cfg_dim16_b16_t1 37654849696703060746 reenter16_le (by decide) 16 15
  have hcore : lllCoreBudget cfg_dim16_b16_t1 ≤ 37654849696707060745 := coreBudget16_le
  have hup : tourPrefixUpper cfg_dim16_b16_t1 37654849696703060746 16 15 ≤ 629915321398820084778 := by
    decide
  have h1 : bkzTotalCyclesCap cfg_dim16_b16_t1 ≤
      37654849696707060745 + 36 + 1 * (629915321398820084778 + 20) + 300002 := by
    unfold bkzTotalCyclesCap tourCap
    have hcfg : cfg_dim16_b16_t1.maxDim = 16 ∧ cfg_dim16_b16_t1.tours = 1 := by decide
    rw [hcfg.1, hcfg.2]
    have hpre' : tourPrefixCap cfg_dim16_b16_t1 16 15 ≤ 629915321398820084778 := hpre.trans hup
    generalize lllCoreBudget cfg_dim16_b16_t1 = lc at hcore ⊢
    generalize tourPrefixCap cfg_dim16_b16_t1 16 15 = tp at hpre' ⊢
    omega
  exact h1.trans (by unfold cycleBound; decide)

/-- Deterministic Primal BKZ-16 (`T = 1`, Cohn–Elkies 2003 degree-39 LP bound + tight `dim-16`
LLL/enumeration cycle accounting) prefix certificate through dimension 16:
`W = 667,570,171,095,527,445,581` (`4,289x` faster than `03d06f9d`/`13d82efb`),
`S = 5,859,484,480`, `γ = 17393637 / 10000000 = 1.7393637`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  bkz_prefix_certificate_gen
    (cfg := cfg_dim16_b16_t1)
    (by unfold SupportedDimension n; decide)
    (by unfold cycleBound MAX_CYCLES; decide)
    (by unfold gammaNumerator gammaDenominator; decide)
    ⟨by decide, by decide, by unfold cfg_dim16_b16_t1 BkzConfig.valid; decide, by decide,
      by unfold fixedSpaceBits spaceBound n gammaNumerator gammaDenominator cfg_dim16_b16_t1
         rw [bkzImage_byteSize]; decide,
      by unfold spaceBound; decide⟩
    (by decide) (by decide) (by decide) (by decide)
    cycleBound_dim16_ge
    (fun _hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_ce16 hkn (by decide) bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99_mono_k hj (by decide))

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate

end HermiteSVP.RiscvChallenge
