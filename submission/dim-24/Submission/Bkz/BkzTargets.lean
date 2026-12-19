import Submission.Bkz.BkzCoroutineExecution
import Submission.BkzMath.Blichfeldt

/-!
# Shared Parametric Target Library (`ref-dim-512-99`, native `δ = 99/100`)

Pre-instantiates `RiscvPrefixCertificate` for all 4 Wave-2 `dim-128` (`BKZ-8/16/20/24`)
targets on top of `BkzCoroutineExecution`, with:
- Exact tight per-`β` node upper bounds `maxEnumNodes (50/37) β` for `β ∈ {8, 16, 20, 24}`
  and exact tight closed-form `cycleBound` (`W ≤ 2^140`) and 64-bit-aligned `spaceBound` (`S`)
  ensuring strict mutual Pareto non-dominance across all 4 `dim-128` points.
- Native `< 2^144` entry bounds via `target_dim128_beta{8,16,20,24}_99` in `BkzCertTable`.
- Zero `sorry`, zero `native_decide`, zero edits to base or `BkzMath` files, strictly standard
  axioms `[propext, Classical.choice, Quot.sound]`.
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
  | 18 => 31 | 19 => 35 | 20 => 41 | 21 => 48 | 22 => 55 | 23 => 64 | _ => 0

private theorem levelBranchBound_99_le (u : Nat) (hu : u < 24) :
    levelBranchBound (50 / 37) u ≤ branchUpper99 u := by
  interval_cases u <;>
    exact levelBranchBound_le_of_lt_sq alpha99_num alpha99_den (by decide)

private theorem maxEnumNodes_99_le (s : Nat) (hs : s ≤ 24) :
    maxEnumNodes (50 / 37) s ≤ maxEnumNodesUpper branchUpper99 s :=
  maxEnumNodes_le_upper (50 / 37) branchUpper99 s (fun u hu => levelBranchBound_99_le u (by omega))

/-- Exact tight node bounds for `maxEnumNodes (50/37) β` across `β ∈ {8, 16, 20, 24}`. -/
theorem maxEnumNodes_99_exact_bounds :
    maxEnumNodes (50 / 37) 8 ≤ 96787 ∧
    maxEnumNodes (50 / 37) 16 ≤ 39528651534061 ∧
    maxEnumNodes (50 / 37) 20 ≤ 25647374974844827961 ∧
    maxEnumNodes (50 / 37) 24 ≤ 177668599505741067424085505 :=
  ⟨(maxEnumNodes_99_le 8 (by omega)).trans (by decide),
   (maxEnumNodes_99_le 16 (by omega)).trans (by decide),
   (maxEnumNodes_99_le 20 (by omega)).trans (by decide),
   (maxEnumNodes_99_le 24 (by omega)).trans (by decide)⟩

/-- Exact closed-form cycle upper bound using `CellRiscv64.final_room`
(`coreBudget ≤ 126985138470697067965779971`) and a proven `nodeUB ≥ maxEnumNodes (50/37) cfg.beta`. -/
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
    (hpost : ∀ j, 1 ≤ j → j ≤ maxDim → postInsertBoundCheck99 maxDim j cfg.beta (2 ^ 144) = true) :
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
    (hpost : postInsertBoundCheck99 maxDim maxDim cfg.beta (2 ^ 144) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate_gen hdim hcyc hmult hs hβ2 hβ36 htours1 htours_lt
    ((bkzTotalCyclesCap_le_exact cfg nodeUB hnodes).trans hW)
    (fun hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_blich hkn hβ36 htours1 gammaNum gammaDen hgamma bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99_mono_k hj hpost)

/-! ## Section 2: All 4 Wave-2 `dim-128` (`BKZ-24/20/16/8`) `RiscvPrefixCertificate`s -/

def cfg_dim128_b24_t1760 : BkzConfig := ⟨128, 24, 1760⟩
def cycleBound_dim128_b24_t1760 : Nat := 126493607631616907893906244544737788239211
def spaceBound_dim128_b24_t1760 : Nat := 81258260608

theorem cert_dim128_b24_t1760 :
    RiscvPrefixCertificate 128 (bkzImage cfg_dim128_b24_t1760)
      cycleBound_dim128_b24_t1760 spaceBound_dim128_b24_t1760 989 5 :=
  mkTargetCert (nodeUB := 177668599505741067424085505)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim128_b24_t1760 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 128 cfg_dim128_b24_t1760 spaceBound_dim128_b24_t1760 989 5
      (by decide) (by decide) (by unfold cfg_dim128_b24_t1760 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2 (by decide)
    target_dim128_beta24_99.1
    target_dim128_beta24_99.2

def cfg_dim128_b20_t1485 : BkzConfig := ⟨128, 20, 1485⟩
def cycleBound_dim128_b20_t1485 : Nat := 13112345726641924555170020219644656
def spaceBound_dim128_b20_t1485 : Nat := 81228354176

theorem cert_dim128_b20_t1485 :
    RiscvPrefixCertificate 128 (bkzImage cfg_dim128_b20_t1485)
      cycleBound_dim128_b20_t1485 spaceBound_dim128_b20_t1485 358 1 :=
  mkTargetCert (nodeUB := 25647374974844827961)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim128_b20_t1485 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 128 cfg_dim128_b20_t1485 spaceBound_dim128_b20_t1485 358 1
      (by decide) (by decide) (by unfold cfg_dim128_b20_t1485 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.1 (by decide)
    target_dim128_beta20_99.1
    target_dim128_beta20_99.2

def cfg_dim128_b16_t2672 : BkzConfig := ⟨128, 16, 2672⟩
def cycleBound_dim128_b16_t2672 : Nat := 43121638802726313713641153109435
def spaceBound_dim128_b16_t2672 : Nat := 81203379328

theorem cert_dim128_b16_t2672 :
    RiscvPrefixCertificate 128 (bkzImage cfg_dim128_b16_t2672)
      cycleBound_dim128_b16_t2672 spaceBound_dim128_b16_t2672 769 1 :=
  mkTargetCert (nodeUB := 39528651534061)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim128_b16_t2672 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 128 cfg_dim128_b16_t2672 spaceBound_dim128_b16_t2672 769 1
      (by decide) (by decide) (by unfold cfg_dim128_b16_t2672 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.1 (by decide)
    target_dim128_beta16_99.1
    target_dim128_beta16_99.2

def cfg_dim128_b8_t4023 : BkzConfig := ⟨128, 8, 4023⟩
def cycleBound_dim128_b8_t4023 : Nat := 64879500917788203940473507254634
def spaceBound_dim128_b8_t4023 : Nat := 81168224384

theorem cert_dim128_b8_t4023 :
    RiscvPrefixCertificate 128 (bkzImage cfg_dim128_b8_t4023)
      cycleBound_dim128_b8_t4023 spaceBound_dim128_b8_t4023 12227 1 :=
  mkTargetCert (nodeUB := 96787)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim128_b8_t4023 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 128 cfg_dim128_b8_t4023 spaceBound_dim128_b8_t4023 12227 1
      (by decide) (by decide) (by unfold cfg_dim128_b8_t4023 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.1 (by decide)
    target_dim128_beta8_99.1
    target_dim128_beta8_99.2

#print axioms cert_dim128_b24_t1760
#print axioms cert_dim128_b20_t1485
#print axioms cert_dim128_b16_t2672
#print axioms cert_dim128_b8_t4023

/-! ## Section 3: Wave-3 Blichfeldt Flagships (`dim-128, 160, 192, 208, 224`, `W ≤ 2^140`) -/

theorem cert_blich_dim128_b24_t1760 :
    RiscvPrefixCertificate 128 (bkzImage cfg_dim128_b24_t1760)
      cycleBound_dim128_b24_t1760 spaceBound_dim128_b24_t1760 1307 25 :=
  mkTargetCertBlich (nodeUB := 177668599505741067424085505)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim128_b24_t1760 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 128 cfg_dim128_b24_t1760 spaceBound_dim128_b24_t1760 1307 25
      (by decide) (by decide) (by unfold cfg_dim128_b24_t1760 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2 (by decide)
    target_blich_dim128_beta24
    (by decide)

def cfg_dim160_b24_t2232 : BkzConfig := ⟨160, 24, 2232⟩
def cycleBound_dim160_b24_t2232 : Nat := 313114460797155997342374113799356783758995
def spaceBound_dim160_b24_t2232 : Nat := 81282158336

theorem cert_blich_dim160_b24_t2232 :
    RiscvPrefixCertificate 160 (bkzImage cfg_dim160_b24_t2232)
      cycleBound_dim160_b24_t2232 spaceBound_dim160_b24_t2232 1413 10 :=
  mkTargetCertBlich (nodeUB := 177668599505741067424085505)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim160_b24_t2232 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 160 cfg_dim160_b24_t2232 spaceBound_dim160_b24_t2232 1413 10
      (by decide) (by decide) (by unfold cfg_dim160_b24_t2232 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2 (by decide)
    target_blich_dim160_beta24
    (by decide)

def cfg_dim192_b24_t3208 : BkzConfig := ⟨192, 24, 3208⟩
def cycleBound_dim192_b24_t3208 : Nat := 777322201746679827862906143099525770273363
def spaceBound_dim192_b24_t3208 : Nat := 81308546432

theorem cert_blich_dim192_b24_t3208 :
    RiscvPrefixCertificate 192 (bkzImage cfg_dim192_b24_t3208)
      cycleBound_dim192_b24_t3208 spaceBound_dim192_b24_t3208 381 1 :=
  mkTargetCertBlich (nodeUB := 177668599505741067424085505)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim192_b24_t3208 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 192 cfg_dim192_b24_t3208 spaceBound_dim192_b24_t3208 381 1
      (by decide) (by decide) (by unfold cfg_dim192_b24_t3208 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2 (by decide)
    target_blich_dim192_beta24
    (by decide)

def cfg_dim208_b24_t3400 : BkzConfig := ⟨208, 24, 3400⟩
def cycleBound_dim208_b24_t3400 : Nat := 1046733019849179182342363323980713733328211
def spaceBound_dim208_b24_t3400 : Nat := 81321058816

theorem cert_blich_dim208_b24_t3400 :
    RiscvPrefixCertificate 208 (bkzImage cfg_dim208_b24_t3400)
      cycleBound_dim208_b24_t3400 spaceBound_dim208_b24_t3400 630 1 :=
  mkTargetCertBlich (nodeUB := 177668599505741067424085505)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim208_b24_t3400 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 208 cfg_dim208_b24_t3400 spaceBound_dim208_b24_t3400 630 1
      (by decide) (by decide) (by unfold cfg_dim208_b24_t3400 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2 (by decide)
    target_blich_dim208_beta24
    (by decide)

def cfg_dim224_b20_t5288 : BkzConfig := ⟨224, 20, 5288⟩
def cycleBound_dim224_b20_t5288 : Nat := 249584674041369478368788483646655651
def spaceBound_dim224_b20_t5288 : Nat := 81282895104

theorem cert_blich_dim224_b20_t5288 :
    RiscvPrefixCertificate 224 (bkzImage cfg_dim224_b20_t5288)
      cycleBound_dim224_b20_t5288 spaceBound_dim224_b20_t5288 2065 1 :=
  mkTargetCertBlich (nodeUB := 25647374974844827961)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim224_b20_t5288 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 224 cfg_dim224_b20_t5288 spaceBound_dim224_b20_t5288 2065 1
      (by decide) (by decide) (by unfold cfg_dim224_b20_t5288 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.1 (by decide)
    target_blich_dim224_beta20
    (by decide)

#print axioms cert_blich_dim128_b24_t1760
#print axioms cert_blich_dim160_b24_t2232
#print axioms cert_blich_dim192_b24_t3208
#print axioms cert_blich_dim208_b24_t3400
#print axioms cert_blich_dim224_b20_t5288

/-! ## Section 4: Wave-4A High-Blocksize Certificates (`β ≤ 36`, `W ≤ 2^256`) -/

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

theorem maxEnumNodes_99_w4_24 :
    maxEnumNodes (50 / 37) 24 ≤ 177668599505741067424085505 :=
  (maxEnumNodes_99_w4_le 24 (by omega)).trans (by decide)

theorem maxEnumNodes_99_w4_28 :
    maxEnumNodes (50 / 37) 28 ≤ 13699301708344707814221480143157139 :=
  (maxEnumNodes_99_w4_le 28 (by omega)).trans (by decide)

theorem maxEnumNodes_99_w4_32 :
    maxEnumNodes (50 / 37) 32 ≤ 11536972363508443106617957751070966352423486 :=
  (maxEnumNodes_99_w4_le 32 (by omega)).trans (by decide)

theorem maxEnumNodes_99_w4_36 :
    maxEnumNodes (50 / 37) 36 ≤ 107381738096798251775861362393163986298952339311161585 :=
  (maxEnumNodes_99_w4_le 36 (by omega)).trans (by decide)


def cfg_w4_dim24_b24_t1 : BkzConfig := ⟨24, 24, 1⟩
def cycleBound_w4_dim24_b24_t1 : Nat := 476594138289976174818007138059481340
def spaceBound_w4_dim24_b24_t1 : Nat := 81181516288

theorem cert_w4_dim24_b24 :
    RiscvPrefixCertificate 24 (bkzImage cfg_w4_dim24_b24_t1)
      cycleBound_w4_dim24_b24_t1 spaceBound_w4_dim24_b24_t1 1021 500 :=
  mkTargetCertBlich (nodeUB := 177668599505741067424085505)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w4_dim24_b24_t1 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 24 cfg_w4_dim24_b24_t1 spaceBound_w4_dim24_b24_t1 1021 500
      (by decide) (by decide) (by unfold cfg_w4_dim24_b24_t1 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_w4_24 (by decide)
    target_blich_dim24_beta24
    (by decide)


def cfg_w4_dim32_b32_t1 : BkzConfig := ⟨32, 32, 1⟩
def cycleBound_w4_dim32_b32_t1 : Nat := 95695545932817627563663370495931296074346513860145134
def spaceBound_w4_dim32_b32_t1 : Nat := 81209497344

theorem cert_w4_dim32_b32 :
    RiscvPrefixCertificate 32 (bkzImage cfg_w4_dim32_b32_t1)
      cycleBound_w4_dim32_b32_t1 spaceBound_w4_dim32_b32_t1 11367 5000 :=
  mkTargetCertBlich (nodeUB := 11536972363508443106617957751070966352423486)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w4_dim32_b32_t1 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 32 cfg_w4_dim32_b32_t1 spaceBound_w4_dim32_b32_t1 11367 5000
      (by decide) (by decide) (by unfold cfg_w4_dim32_b32_t1 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_w4_32 (by decide)
    target_blich_dim32_beta32
    (by decide)


def cfg_w4_dim36_b36_t1 : BkzConfig := ⟨36, 36, 1⟩
def cycleBound_w4_dim36_b36_t1 : Nat := 1412041744507680650038244512724045518002715044153969102460488796
def spaceBound_w4_dim36_b36_t1 : Nat := 81229082112

theorem cert_w4_dim36_b36 :
    RiscvPrefixCertificate 36 (bkzImage cfg_w4_dim36_b36_t1)
      cycleBound_w4_dim36_b36_t1 spaceBound_w4_dim36_b36_t1 11899 5000 :=
  mkTargetCertBlich (nodeUB := 107381738096798251775861362393163986298952339311161585)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w4_dim36_b36_t1 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 36 cfg_w4_dim36_b36_t1 spaceBound_w4_dim36_b36_t1 11899 5000
      (by decide) (by decide) (by unfold cfg_w4_dim36_b36_t1 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_w4_36 (by decide)
    target_blich_dim36_beta36
    (by decide)


def cfg_w4_dim64_b36_t650 : BkzConfig := ⟨64, 36, 650⟩
def cycleBound_w4_dim64_b36_t650 : Nat := 5138102355283953886740448500832474175095978221665933748412649578861
def spaceBound_w4_dim64_b36_t650 : Nat := 81274051456

theorem cert_w4_dim64_b36 :
    RiscvPrefixCertificate 64 (bkzImage cfg_w4_dim64_b36_t650)
      cycleBound_w4_dim64_b36_t650 spaceBound_w4_dim64_b36_t650 2519 500 :=
  mkTargetCertBlich (nodeUB := 107381738096798251775861362393163986298952339311161585)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w4_dim64_b36_t650 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_w4_dim64_b36_t650 spaceBound_w4_dim64_b36_t650 2519 500
      (by decide) (by decide) (by unfold cfg_w4_dim64_b36_t650 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_w4_36 (by decide)
    target_blich_dim64_beta36_w4
    (by decide)


def cfg_w4_dim128_b36_t1400 : BkzConfig := ⟨128, 36, 1400⟩
def cycleBound_w4_dim128_b36_t1400 : Nat := 88268526343964557991096629963175474225619481657715763375590636809411
def spaceBound_w4_dim128_b36_t1400 : Nat := 81377561216

theorem cert_w4_dim128_b36 :
    RiscvPrefixCertificate 128 (bkzImage cfg_w4_dim128_b36_t1400)
      cycleBound_w4_dim128_b36_t1400 spaceBound_w4_dim128_b36_t1400 2391 100 :=
  mkTargetCertBlich (nodeUB := 107381738096798251775861362393163986298952339311161585)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w4_dim128_b36_t1400 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 128 cfg_w4_dim128_b36_t1400 spaceBound_w4_dim128_b36_t1400 2391 100
      (by decide) (by decide) (by unfold cfg_w4_dim128_b36_t1400 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_w4_36 (by decide)
    target_blich_dim128_beta36_w4
    (by decide)


def cfg_w4_dim160_b36_t1950 : BkzConfig := ⟨160, 36, 1950⟩
def cycleBound_w4_dim160_b36_t1950 : Nat := 239980095785821139490486083025618712471211741703697009856637718232661
def spaceBound_w4_dim160_b36_t1950 : Nat := 81429522944

theorem cert_w4_dim160_b36 :
    RiscvPrefixCertificate 160 (bkzImage cfg_w4_dim160_b36_t1950)
      cycleBound_w4_dim160_b36_t1950 spaceBound_w4_dim160_b36_t1950 2627 50 :=
  mkTargetCertBlich (nodeUB := 107381738096798251775861362393163986298952339311161585)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w4_dim160_b36_t1950 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 160 cfg_w4_dim160_b36_t1950 spaceBound_w4_dim160_b36_t1950 2627 50
      (by decide) (by decide) (by unfold cfg_w4_dim160_b36_t1950 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_w4_36 (by decide)
    target_blich_dim160_beta36_w4
    (by decide)


def cfg_w4_dim192_b36_t2800 : BkzConfig := ⟨192, 36, 2800⟩
def cycleBound_w4_dim192_b36_t2800 : Nat := 595199986066810394866076110651366300541049738247787603395136261204411
def spaceBound_w4_dim192_b36_t2800 : Nat := 81483966848

theorem cert_w4_dim192_b36 :
    RiscvPrefixCertificate 192 (bkzImage cfg_w4_dim192_b36_t2800)
      cycleBound_w4_dim192_b36_t2800 spaceBound_w4_dim192_b36_t2800 1157 10 :=
  mkTargetCertBlich (nodeUB := 107381738096798251775861362393163986298952339311161585)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w4_dim192_b36_t2800 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 192 cfg_w4_dim192_b36_t2800 spaceBound_w4_dim192_b36_t2800 1157 10
      (by decide) (by decide) (by unfold cfg_w4_dim192_b36_t2800 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_w4_36 (by decide)
    target_blich_dim192_beta36_w4
    (by decide)


def cfg_w4_dim208_b28_t4100 : BkzConfig := ⟨208, 28, 4100⟩
def cycleBound_w4_dim208_b28_t4100 : Nat := 111973915450372576871116830198221828705541778940911
def spaceBound_w4_dim208_b28_t4100 : Nat := 81376249088

theorem cert_w4_dim208_b28 :
    RiscvPrefixCertificate 208 (bkzImage cfg_w4_dim208_b28_t4100)
      cycleBound_w4_dim208_b28_t4100 spaceBound_w4_dim208_b28_t4100 1862 5 :=
  mkTargetCertBlich (nodeUB := 13699301708344707814221480143157139)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_w4_dim208_b28_t4100 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 208 cfg_w4_dim208_b28_t4100 spaceBound_w4_dim208_b28_t4100 1862 5
      (by decide) (by decide) (by unfold cfg_w4_dim208_b28_t4100 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_w4_28 (by decide)
    target_blich_dim208_beta28_w4
    (by decide)

end HermiteSVP.Bkz.Targets
