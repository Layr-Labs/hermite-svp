import Submission.Bkz.BkzCoroutineExecution
import Submission.BkzMath.Blichfeldt

/-!
# Shared Parametric Target Library (`ref-dim-1024-99`, native `δ = 99/100`)

Pre-instantiates `RiscvPrefixCertificate` for the Wave-4B large-dimension Blichfeldt flagships
(`dim-256/320/400/512`, `BKZ-36` and `BKZ-12`) on top of `BkzCoroutineExecution`, with:
- Tight per-`β` node upper bounds `maxEnumNodes (50/37) β` for `β ∈ {12, 36}`,
  exact closed-form `cycleBound` (`W ≤ 2^256`) and 64-bit-aligned `spaceBound` (`S`).
- Native `< 2^272` entry bounds (`postInsertBoundCheck99 n n β (2 ^ 272) = true`).
- Zero `sorry`, zero `native_decide`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

namespace HermiteSVP.Bkz.Targets

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate HermiteSVP.Lll
open HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.Program
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution
open HermiteSVP.Bkz.CoroutineExecution

/-! ## Section 1: Exact Tight `maxEnumNodes (50/37) β` Bounds & Closed-Form Cycle/Space Helpers -/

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

private def branchUpper99 : Nat → Nat
  | 0 => 3 | 1 => 3 | 2 => 3 | 3 => 4 | 4 => 4 | 5 => 5 | 6 => 5 | 7 => 6 | 8 => 7 | 9 => 8
  | 10 => 10 | 11 => 11 | 12 => 13 | 13 => 15 | 14 => 17 | 15 => 20 | 16 => 23 | 17 => 26
  | 18 => 31 | 19 => 35 | 20 => 41 | 21 => 48 | 22 => 55 | 23 => 64
  | 24 => 75 | 25 => 87 | 26 => 101 | 27 => 117 | 28 => 136 | 29 => 158
  | 30 => 184 | 31 => 213 | 32 => 248 | 33 => 288 | 34 => 335 | 35 => 389 | _ => 0

private theorem levelBranchBound_99_le (u : Nat) (hu : u < 36) :
    levelBranchBound (50 / 37) u ≤ branchUpper99 u := by
  interval_cases u <;>
    exact levelBranchBound_le_of_lt_sq alpha99_num alpha99_den (by decide)

private theorem maxEnumNodes_99_le (s : Nat) (hs : s ≤ 36) :
    maxEnumNodes (50 / 37) s ≤ maxEnumNodesUpper branchUpper99 s :=
  maxEnumNodes_le_upper (50 / 37) branchUpper99 s (fun u hu => levelBranchBound_99_le u (by omega))

/-- Exact tight node bounds for `maxEnumNodes (50/37) β` for `β ∈ {12, 36}`. -/
theorem maxEnumNodes_99_12 : maxEnumNodes (50 / 37) 12 ≤ 596208922 :=
  (maxEnumNodes_99_le 12 (by omega)).trans (by decide)

theorem maxEnumNodes_99_36 :
    maxEnumNodes (50 / 37) 36 ≤ 107381738096798251775861362393163986298952339311161585 :=
  (maxEnumNodes_99_le 36 (by omega)).trans (by decide)

/-- Exact closed-form cycle upper bound using `CellRiscv64.final_room`
(`coreBudget ≤ 103509136716849086601379600387`) and a proven `nodeUB ≥ maxEnumNodes (50/37) cfg.beta`. -/
def exactCyclesUpper (cfg : BkzConfig) (nodeUB : Nat) : Nat :=
  let coreHi := 103509136716849086601379600387
  let enumB := blk03CyclesBound cfg + blk04CyclesBound cfg + 3 * enumNodeCycles cfg * nodeUB + 64
  let posStep := enumB + insertCyclesCap cfg + coreHi + 64
  let tourB := (cfg.maxDim - 1) * posStep + 20
  coreHi + 38 + cfg.tours * tourB + 300002

theorem bkzTotalCyclesCap_le_exact (cfg : BkzConfig) (nodeUB : Nat)
    (hnodes : maxEnumNodes (50 / 37) cfg.beta ≤ nodeUB) :
    bkzTotalCyclesCap cfg ≤ exactCyclesUpper cfg nodeUB := by
  have hcore : CellRiscv64.coreBudget ≤ 103509136716849086601379600387 :=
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
        insertCyclesCap cfg + 103509136716849086601379600387 + 64 := by
    omega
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

private theorem mkTargetCert {maxDim cycleBound spaceBound gammaNum gammaDen nodeUB : Nat}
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
      bkzHermiteBound gammaBarRatFine (99 / 100) j cfg.beta cfg.tours ≤ (gammaNum : ℝ) / (gammaDen : ℝ))
    (hpost : ∀ j, 1 ≤ j → j ≤ maxDim → postInsertBoundCheck99 maxDim j cfg.beta (2 ^ 272) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate hdim hcyc hmult hs hβ2 hβ36 htours1 htours_lt
    ((bkzTotalCyclesCap_le_exact cfg nodeUB hnodes).trans hW)
    hgamma hpost

private theorem mkTargetCertBlich {maxDim cycleBound spaceBound gammaNum gammaDen nodeUB : Nat}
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
    (hpost : postInsertBoundCheck99 maxDim maxDim cfg.beta (2 ^ 272) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate_gen hdim hcyc hmult hs hβ2 hβ36 htours1 htours_lt
    ((bkzTotalCyclesCap_le_exact cfg nodeUB hnodes).trans hW)
    (fun hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_blich hkn hβ36 htours1 gammaNum gammaDen hgamma bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99_mono_k hj hpost)

/-! ## Section 3: Wave-4B Large-Dimension Blichfeldt Flagships (`dim-256, 320, 400, 512`, `W ≤ 2^256`) -/

def cfg_dim256_b36_t3770 : BkzConfig := ⟨256, 36, 3770⟩
def cycleBound_dim256_b36_t3770 : Nat := 6589265748027786453888422312402929291049565680711659755687918526569477
def spaceBound_dim256_b36_t3770 : Nat := 1200480535680

theorem cert_blich_dim256_b36_t3770 :
    RiscvPrefixCertificate 256 (bkzImage cfg_dim256_b36_t3770)
      cycleBound_dim256_b36_t3770 spaceBound_dim256_b36_t3770 565 1 :=
  mkTargetCertBlich (nodeUB := 107381738096798251775861362393163986298952339311161585)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim256_b36_t3770 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 256 cfg_dim256_b36_t3770 spaceBound_dim256_b36_t3770 565 1
      (by decide) (by decide) (by unfold cfg_dim256_b36_t3770 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_36 (by decide)
    target_blich_dim256_beta36
    (by decide)

#print axioms cert_blich_dim256_b36_t3770

def cfg_dim320_b36_t6058 : BkzConfig := ⟨320, 36, 6058⟩
def cycleBound_dim320_b36_t6058 : Nat := 20684238727249352706594143214328207844511370289164398466424065831062565
def spaceBound_dim320_b36_t6058 : Nat := 1200676866688

theorem cert_blich_dim320_b36_t6058 :
    RiscvPrefixCertificate 320 (bkzImage cfg_dim320_b36_t6058)
      cycleBound_dim320_b36_t6058 spaceBound_dim320_b36_t6058 2750 1 :=
  mkTargetCertBlich (nodeUB := 107381738096798251775861362393163986298952339311161585)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim320_b36_t6058 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 320 cfg_dim320_b36_t6058 spaceBound_dim320_b36_t6058 2750 1
      (by decide) (by decide) (by unfold cfg_dim320_b36_t6058 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_36 (by decide)
    target_blich_dim320_beta36
    (by decide)

#print axioms cert_blich_dim320_b36_t6058

def cfg_dim400_b36_t9798 : BkzConfig := ⟨400, 36, 9798⟩
def cycleBound_dim400_b36_t9798 : Nat := 65349931696430157596067210263158995119734806751358252730530349937915565
def spaceBound_dim400_b36_t9798 : Nat := 1200923780608

theorem cert_blich_dim400_b36_t9798 :
    RiscvPrefixCertificate 400 (bkzImage cfg_dim400_b36_t9798)
      cycleBound_dim400_b36_t9798 spaceBound_dim400_b36_t9798 19900 1 :=
  mkTargetCertBlich (nodeUB := 107381738096798251775861362393163986298952339311161585)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim400_b36_t9798 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 400 cfg_dim400_b36_t9798 spaceBound_dim400_b36_t9798 19900 1
      (by decide) (by decide) (by unfold cfg_dim400_b36_t9798 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_36 (by decide)
    target_blich_dim400_beta36
    (by decide)

#print axioms cert_blich_dim400_b36_t9798

/- `dim-512 β=36` awaits tightened post-insertion norm bound (`TightRowNorm.lean`);
   `dim-512 β=12` below is already certified under `postInsertBoundCheck99` (< 2^272). -/

def cfg_dim512_b12_t46236 : BkzConfig := ⟨512, 12, 46236⟩
def cycleBound_dim512_b12_t46236 : Nat := 2445568660383662214780263622856573871
def spaceBound_dim512_b12_t46236 : Nat := 1199903891584

theorem cert_blich_dim512_b12_t46236 :
    RiscvPrefixCertificate 512 (bkzImage cfg_dim512_b12_t46236)
      cycleBound_dim512_b12_t46236 spaceBound_dim512_b12_t46236 6100000000 1 :=
  mkTargetCertBlich (nodeUB := 596208922)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim512_b12_t46236 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 512 cfg_dim512_b12_t46236 spaceBound_dim512_b12_t46236 6100000000 1
      (by decide) (by decide) (by unfold cfg_dim512_b12_t46236 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_12 (by decide)
    target_blich_dim512_beta12
    (by decide)

#print axioms cert_blich_dim512_b12_t46236

end HermiteSVP.Bkz.Targets
