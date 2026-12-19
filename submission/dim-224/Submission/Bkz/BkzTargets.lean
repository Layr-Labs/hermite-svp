import Submission.Bkz.BkzCoroutineExecution
import Submission.BkzMath.Blichfeldt

/-!
# Tightened 81 GiB BKZ Target Library (`TightRowNorm.lean`, `dim-208/224/256`)

Certifies three new 81 GiB (`EntryBound < 2^144`, 13-limb) BKZ targets enabled by the
exact Lovasz-chain `TightRowNorm.lean` post-insert bound (`postInsertTightCheck`):
- `dim-208` BKZ-36 (`T = 3300`): `γ = 1717 / 10 = 171.7` (3.67x better than live `630`, 2.17x better than BKZ-28 `372.4`)
- `dim-224` BKZ-28 (`T = 4800`): `γ = 5875 / 10 = 587.5` (4.45x better than live `2,616`)
- `dim-256` BKZ-12 (`T = 16000`): `γ = 75,922` (15x smaller space than 1.2 TB BKZ-36, 2,858x better than LLL `2.17e8`)

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace HermiteSVP.Bkz.Targets

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate HermiteSVP.Lll
open HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution
open HermiteSVP.Bkz.CoroutineExecution

/-! ## Section 1: Exact Tight `maxEnumNodes (50/37) β` Bounds up to `β = 36` -/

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

private def maxEnumNodesUpper (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | u + 1 => 1 + f u * maxEnumNodesUpper f u

private theorem maxEnumNodes_le_upper (α : Rat) (f : Nat → Nat) (s : Nat)
    (hf : ∀ u < s, levelBranchBound α u ≤ f u) :
    maxEnumNodes α s ≤ maxEnumNodesUpper f s := by
  induction s with
  | zero => exact le_rfl
  | succ u ih =>
    rw [show maxEnumNodes α (u + 1) = 1 + levelBranchBound α u * maxEnumNodes α u from rfl,
      show maxEnumNodesUpper f (u + 1) = 1 + f u * maxEnumNodesUpper f u from rfl]
    exact Nat.add_le_add_left
      (Nat.mul_le_mul (hf u (Nat.lt_succ_self u)) (ih fun v hv => hf v (Nat.lt_trans hv (Nat.lt_succ_self u)))) 1

private theorem alpha99_num : (((50 / 37 : Rat)).num).toNat = 50 := by norm_num
private theorem alpha99_den : ((50 / 37 : Rat)).den = 37 := by norm_num

private def branchUpper99_w4 : Nat → Nat
  | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 4 | 4 => 4 | 5 => 5 | 6 => 5 | 7 => 6 | 8 => 7 | 9 => 8
  | 10 => 10 | 11 => 11 | 12 => 13 | 13 => 15 | 14 => 17 | 15 => 20 | 16 => 23 | 17 => 26
  | 18 => 31 | 19 => 35 | 20 => 41 | 21 => 48 | 22 => 55 | 23 => 64
  | 24 => 75 | 25 => 87 | 26 => 101 | 27 => 117 | 28 => 136 | 29 => 158
  | 30 => 184 | 31 => 213 | 32 => 248 | 33 => 288 | 34 => 335 | 35 => 389 | _ => 0

private theorem levelBranchBound_99_w4_le (u : Nat) (hu : u < 36) :
    levelBranchBound (50 / 37) u ≤ branchUpper99_w4 u := by
  interval_cases u <;>
    exact levelBranchBound_le_of_lt_sq alpha99_num alpha99_den (by decide)

private theorem maxEnumNodes_99_w4_le (s : Nat) (hs : s ≤ 36) :
    maxEnumNodes (50 / 37) s ≤ maxEnumNodesUpper branchUpper99_w4 s :=
  maxEnumNodes_le_upper (50 / 37) branchUpper99_w4 s (fun u hu => levelBranchBound_99_w4_le u (by omega))

theorem maxEnumNodes_99_tight_bounds :
    maxEnumNodes (50 / 37) 12 ≤ 596208922 ∧
    maxEnumNodes (50 / 37) 28 ≤ 13699301708344707814221480143157139 ∧
    maxEnumNodes (50 / 37) 36 ≤ 107381738096798251775861362393163986298952339311161585 :=
  ⟨(maxEnumNodes_99_w4_le 12 (by omega)).trans (by decide),
   (maxEnumNodes_99_w4_le 28 (by omega)).trans (by decide),
   (maxEnumNodes_99_w4_le 36 (by omega)).trans (by decide)⟩

/-! ## Section 2: Exact Closed-Form Cycle/Space Helpers & Tight Constructor -/

def exactCyclesUpper (cfg : BkzConfig) (nodeUB : Nat) : Nat :=
  let coreHi := 126985138470697067965779971
  let enumB := blk03CyclesBound cfg + blk04CyclesBound cfg + 3 * enumNodeCycles cfg * nodeUB + 64
  let posStep := enumB + insertCyclesCap cfg + coreHi + 64
  let tourB := (cfg.maxDim - 1) * posStep + 20
  coreHi + 38 + cfg.tours * tourB + 300002

theorem bkzTotalCyclesCap_le_exact (cfg : BkzConfig) (nodeUB : Nat)
    (hnodes : maxEnumNodes (50 / 37) cfg.beta ≤ nodeUB) :
    bkzTotalCyclesCap cfg ≤ exactCyclesUpper cfg nodeUB := by
  have hcore : CellRiscv64.coreBudget ≤ 126985138470697067965779971 :=
    le_trans (Nat.le_add_right _ 300000) CellRiscv64.final_room
  unfold bkzTotalCyclesCap tourCap posStepCap enumCyclesBound exactCyclesUpper
  dsimp only
  generalize CellRiscv64.coreBudget = cb at hcore ⊢
  have h1 : 3 * enumNodeCycles cfg * maxEnumNodes (50 / 37) cfg.beta ≤
      3 * enumNodeCycles cfg * nodeUB :=
    Nat.mul_le_mul_left _ hnodes
  have h2 :
      blk03CyclesBound cfg + blk04CyclesBound cfg +
        3 * enumNodeCycles cfg * maxEnumNodes (50 / 37) cfg.beta + 64 +
        insertCyclesCap cfg + cb + 64 ≤
      blk03CyclesBound cfg + blk04CyclesBound cfg +
        3 * enumNodeCycles cfg * nodeUB + 64 +
        insertCyclesCap cfg + 126985138470697067965779971 + 64 := by
    omega
  have h3 := Nat.mul_le_mul_left (cfg.maxDim - 1) h2
  have h4 := Nat.mul_le_mul_left cfg.tours (Nat.add_le_add_right h3 20)
  omega

private theorem mkSpaceOk (maxDim : Nat) (cfg : BkzConfig) (S a b : Nat)
    (h1 : maxDim ≤ 512) (h2 : maxDim ≤ cfg.maxDim) (h3 : cfg.valid)
    (h4 : outputLimbs maxDim a b ≤ 9)
    (h5 : 33 * WORD_BITS + 8 * (21592 + inputBytes maxDim maxDim + outputBytes maxDim maxDim a b) +
          8 * totalScratchBytes cfg + 8 ≤ S)
    (h6 : S < 2 ^ 60) : BkzSpaceOk maxDim cfg S a b :=
  ⟨h1, h2, h3, h4, by unfold fixedSpaceBits; rw [bkzImage_byteSize]; exact h5, h6⟩

private theorem mkTargetCertBlichTight {maxDim cycleBound spaceBound gammaNum gammaDen nodeUB : Nat}
    {cfg : BkzConfig}
    (hdim : SupportedDimension maxDim)
    (hcyc : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES)
    (hmult : 0 < gammaNum ∧ 0 < gammaDen)
    (hs : BkzSpaceOk maxDim cfg spaceBound gammaNum gammaDen)
    (hβ2 : 2 ≤ cfg.beta) (hβ36 : cfg.beta ≤ 36)
    (htours1 : 1 ≤ cfg.tours) (htours_lt : cfg.tours < 2 ^ 33)
    (hnodes : maxEnumNodes (50 / 37) cfg.beta ≤ nodeUB)
    (hW : exactCyclesUpper cfg nodeUB ≤ cycleBound)
    (hgamma : ∀ j, 1 ≤ j → j ≤ maxDim →
      bkzHermiteBound gammaBarRatBlich (99 / 100) j cfg.beta cfg.tours ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (hpost : ∀ j, 1 ≤ j → j ≤ maxDim → postInsertTightCheck maxDim j cfg.beta = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate_gen hdim hcyc hmult hs hβ2 hβ36 htours1 htours_lt
    ((bkzTotalCyclesCap_le_exact cfg nodeUB hnodes).trans hW)
    (fun hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_blich hkn hβ36 htours1 gammaNum gammaDen hgamma bas hdet bOut hrun)
    hpost

/-! ## Section 3: Wave-5A Tightened 81 GiB Targets (`dim-208`, `dim-224`, `dim-256`) -/

def cfg_tight_dim208_b36_t3300 : BkzConfig := ⟨208, 36, 3300⟩
def cycleBound_tight_dim208_b36_t3300 : Nat :=
  891274752313684664133085640074776629740194104077587568303360263183711
def spaceBound_tight_dim208_b36_t3300 : Nat := 81510554368

theorem postInsertTight_dim208_b36 :
    ∀ j, 1 ≤ j → j ≤ 208 → postInsertTightCheck 208 j 36 = true :=
  postInsertTight_all_of_list (by decide)

theorem cert_tight_dim208_b36_t3300 :
    RiscvPrefixCertificate 208 (bkzImage cfg_tight_dim208_b36_t3300)
      cycleBound_tight_dim208_b36_t3300 spaceBound_tight_dim208_b36_t3300 1717 10 :=
  mkTargetCertBlichTight
    (nodeUB := 107381738096798251775861362393163986298952339311161585)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_tight_dim208_b36_t3300 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 208 cfg_tight_dim208_b36_t3300 spaceBound_tight_dim208_b36_t3300 1717 10
      (by decide) (by decide) (by unfold cfg_tight_dim208_b36_t3300 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_tight_bounds.2.2 (by decide)
    target_blich_tight_dim208_beta36
    postInsertTight_dim208_b36

def cfg_tight_dim224_b28_t4800 : BkzConfig := ⟨224, 28, 4800⟩
def cycleBound_tight_dim224_b28_t4800 : Nat :=
  163791652301594150841547539604346310991520428897611
def spaceBound_tight_dim224_b28_t4800 : Nat := 81392802560

theorem postInsertTight_dim224_b28 :
    ∀ j, 1 ≤ j → j ≤ 224 → postInsertTightCheck 224 j 28 = true :=
  postInsertTight_all_of_list (by decide)

theorem cert_tight_dim224_b28_t4800 :
    RiscvPrefixCertificate 224 (bkzImage cfg_tight_dim224_b28_t4800)
      cycleBound_tight_dim224_b28_t4800 spaceBound_tight_dim224_b28_t4800 5875 10 :=
  mkTargetCertBlichTight
    (nodeUB := 13699301708344707814221480143157139)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_tight_dim224_b28_t4800 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 224 cfg_tight_dim224_b28_t4800 spaceBound_tight_dim224_b28_t4800 5875 10
      (by decide) (by decide) (by unfold cfg_tight_dim224_b28_t4800 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_tight_bounds.2.1 (by decide)
    target_blich_tight_dim224_beta28
    postInsertTight_dim224_b28

def cfg_tight_dim256_b12_t16000 : BkzConfig := ⟨256, 12, 16000⟩
def cycleBound_tight_dim256_b12_t16000 : Nat :=
  518099508850317561087806229360011
def spaceBound_tight_dim256_b12_t16000 : Nat := 81215478912

theorem postInsertTight_dim256_b12 :
    ∀ j, 1 ≤ j → j ≤ 256 → postInsertTightCheck 256 j 12 = true :=
  postInsertTight_all_of_list (by decide)

theorem cert_tight_dim256_b12_t16000 :
    RiscvPrefixCertificate 256 (bkzImage cfg_tight_dim256_b12_t16000)
      cycleBound_tight_dim256_b12_t16000 spaceBound_tight_dim256_b12_t16000 75922 1 :=
  mkTargetCertBlichTight
    (nodeUB := 596208922)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_tight_dim256_b12_t16000 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 256 cfg_tight_dim256_b12_t16000 spaceBound_tight_dim256_b12_t16000 75922 1
      (by decide) (by decide) (by unfold cfg_tight_dim256_b12_t16000 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_tight_bounds.1 (by decide)
    target_blich_tight_dim256_beta12
    postInsertTight_dim256_b12

#print axioms cert_tight_dim208_b36_t3300
#print axioms cert_tight_dim224_b28_t4800
#print axioms cert_tight_dim256_b12_t16000

end HermiteSVP.Bkz.Targets
