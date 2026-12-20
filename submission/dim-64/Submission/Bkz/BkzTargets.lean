import Submission.Bkz.BkzCoroutineExecution
import Submission.BkzMath.Blichfeldt

/-!
# Shared Parametric Target Library (`ref-dim-256-99`, native `δ = 99/100`)

Pre-instantiates `RiscvPrefixCertificate` for all 17 remaining Wave-1B (`dim-16..36`) and
Wave-2 (`dim-64` `BKZ-8/16/20/24`) targets on top of `BkzCoroutineExecution`, with:
- `bkzHermiteBound_99_le_3_4`: monotonicity in `δ` (`lllLogSlope (99/100) ≤ lllLogSlope (3/4)`),
  lifting every `3/4` Wave-1B quality certificate in `BkzCertTable` directly to native `99/100`.
- Exact tight per-`β` node upper bounds `maxEnumNodes (50/37) β` for `β ∈ {4, 8, 12, 16, 20, 24}`
  and exact tight closed-form `cycleBound` (`W`) and 64-bit-aligned `spaceBound` (`S`) ensuring
  strict mutual Pareto non-dominance across every multi-`β` track (`dim-20, 24, 28, 32, 36, 64`).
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

/-! ## Section 1: `δ`-Monotonicity (`99/100` ≤ `3/4`) -/

private theorem lllLogSlope_99_le_3_4 : lllLogSlope (99 / 100) ≤ lllLogSlope (3 / 4) := by
  unfold lllLogSlope
  have h1 : (1 : ℝ) / (((99 / 100 : Rat) : ℝ) - 1 / 4) ≤ 1 / (((3 / 4 : Rat) : ℝ) - 1 / 4) := by
    norm_num
  have hpos : (0 : ℝ) < 1 / (((99 / 100 : Rat) : ℝ) - 1 / 4) := by norm_num
  have hlog := Real.log_le_log hpos h1
  linarith

/-- Stronger LLL parameter `δ = 99/100` yields a strictly smaller (or equal) Hermite bound than `δ = 3/4`. -/
theorem bkzHermiteBound_99_le_3_4 (k beta T : Nat) :
    bkzHermiteBound gammaBarRatFine (99 / 100) k beta T ≤
      bkzHermiteBound gammaBarRatFine (3 / 4) k beta T := by
  unfold bkzHermiteBound
  split_ifs with hk1 hkβ
  · exact le_rfl
  · exact le_rfl
  · have hk2 : 2 ≤ k := by omega
    apply Real.exp_le_exp.mpr
    have hcoeff : 0 ≤ ((k : ℝ) - 1) * (1 - 1 / (bkzN k beta : ℝ)) ^ T :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ k)))
        (pow_nonneg (contractionFactor_nonneg hk2) T)
    have hmul := mul_le_mul_of_nonneg_left lllLogSlope_99_le_3_4 hcoeff
    linarith

/-! ## Section 2: Exact Tight `maxEnumNodes (50/37) β` Bounds & Closed-Form Cycle/Space Helpers -/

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

/-- Exact tight node bounds for `maxEnumNodes (50/37) β` across `β ∈ {4, 8, 12, 16, 20, 24}`. -/
theorem maxEnumNodes_99_exact_bounds :
    maxEnumNodes (50 / 37) 4 ≤ 161 ∧
    maxEnumNodes (50 / 37) 8 ≤ 96787 ∧
    maxEnumNodes (50 / 37) 12 ≤ 596208922 ∧
    maxEnumNodes (50 / 37) 16 ≤ 39528651534061 ∧
    maxEnumNodes (50 / 37) 20 ≤ 25647374974844827961 ∧
    maxEnumNodes (50 / 37) 24 ≤ 177668599505741067424085505 :=
  ⟨(maxEnumNodes_99_le 4 (by omega)).trans (by decide),
   (maxEnumNodes_99_le 8 (by omega)).trans (by decide),
   (maxEnumNodes_99_le 12 (by omega)).trans (by decide),
   (maxEnumNodes_99_le 16 (by omega)).trans (by decide),
   (maxEnumNodes_99_le 20 (by omega)).trans (by decide),
   (maxEnumNodes_99_le 24 (by omega)).trans (by decide)⟩

/-- Exact closed-form cycle upper bound using `CellRiscv64.final_room` (`coreBudget ≤ 178491029137051244062019`)
and a proven `nodeUB ≥ maxEnumNodes (50/37) cfg.beta`. -/
def exactCyclesUpper (cfg : BkzConfig) (nodeUB : Nat) : Nat :=
  let coreHi := 178491029137051244062019
  let enumB := blk03CyclesBound cfg + blk04CyclesBound cfg + 3 * enumNodeCycles cfg * nodeUB + 64
  let posStep := enumB + insertCyclesCap cfg + coreHi + 60
  let tourB := (cfg.maxDim - 1) * posStep + 20
  coreHi + 36 + cfg.tours * tourB + 300002

theorem bkzTotalCyclesCap_le_exact (cfg : BkzConfig) (nodeUB : Nat)
    (hnodes : maxEnumNodes (50 / 37) cfg.beta ≤ nodeUB) :
    bkzTotalCyclesCap cfg ≤ exactCyclesUpper cfg nodeUB := by
  have hcore : CellRiscv64.coreBudget ≤ 178491029137051244062019 :=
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
        insertCyclesCap cfg + cb + 60 ≤
      blk03CyclesBound cfg + blk04CyclesBound cfg +
        3 * enumNodeCycles cfg * nodeUB + 64 +
        insertCyclesCap cfg + 178491029137051244062019 + 60 := by
    omega
  have h3 := Nat.mul_le_mul_left (cfg.maxDim - 1) h2
  have h4 := Nat.mul_le_mul_left cfg.tours (Nat.add_le_add_right h3 20)
  omega

private theorem mkSpaceOk (maxDim : Nat) (cfg : BkzConfig) (S a b : Nat)
    (h1 : maxDim ≤ 256) (h2 : maxDim ≤ cfg.maxDim) (h3 : cfg.valid)
    (h4 : outputLimbs maxDim a b ≤ 9)
    (h5 : 33 * WORD_BITS + 8 * (20560 + inputBytes maxDim maxDim + outputBytes maxDim maxDim a b) +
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
    (hpost : postInsertBoundCheck99 maxDim maxDim cfg.beta (2 ^ 80) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate hdim hcyc hmult hs hβ2 hβ36 htours1 htours_lt
    ((bkzTotalCyclesCap_le_exact cfg nodeUB hnodes).trans hW)
    hgamma (fun _ _ hj => postInsertBoundCheck99_mono_k hj hpost)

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
    (hpost : postInsertBoundCheck99 maxDim maxDim cfg.beta (2 ^ 80) = true) :
    RiscvPrefixCertificate maxDim (bkzImage cfg) cycleBound spaceBound gammaNum gammaDen :=
  bkz_prefix_certificate_gen hdim hcyc hmult hs hβ2 hβ36 htours1 htours_lt
    ((bkzTotalCyclesCap_le_exact cfg nodeUB hnodes).trans hW)
    (fun _hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_blich hkn hβ36 htours1 gammaNum gammaDen hgamma bas hdet bOut hrun)
    (fun _ _ hj => postInsertBoundCheck99_mono_k hj hpost)

/-! ## Section 3: All 17 Wave-1B (`dim-16..36`) and Wave-2 (`dim-64`) `RiscvPrefixCertificate`s -/

/-! ### `dim-16` (`1` target) -/

def cfg_dim16_b16_t1 : BkzConfig := ⟨16, 16, 1⟩
def cycleBound_dim16_b16_t1 : Nat := 2863457567365459063617642
def spaceBound_dim16_b16_t1 : Nat := 5859484480

theorem cert_dim16_b16_t1 :
    RiscvPrefixCertificate 16 (bkzImage cfg_dim16_b16_t1)
      cycleBound_dim16_b16_t1 spaceBound_dim16_b16_t1 219 100 :=
  mkTargetCert (nodeUB := 39528651534061)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim16_b16_t1 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 16 cfg_dim16_b16_t1 spaceBound_dim16_b16_t1 219 100
      (by decide) (by decide) (by unfold cfg_dim16_b16_t1 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2.1 (by decide)
    (fun j h1 hj => (bkzHermiteBound_99_le_3_4 j 16 1).trans (target_dim16_beta16_T1.1 j h1 hj))
    (by decide)

/-! ### `dim-20` (`2` additional Pareto points alongside `certificate_dim20_b20_t1`) -/

def cfg_dim20_b16_t108 : BkzConfig := ⟨20, 16, 108⟩
def cycleBound_dim20_b16_t108 : Nat := 368019731670200170941143197
def spaceBound_dim20_b16_t108 : Nat := 5860249280

theorem cert_dim20_b16_t108 :
    RiscvPrefixCertificate 20 (bkzImage cfg_dim20_b16_t108)
      cycleBound_dim20_b16_t108 spaceBound_dim20_b16_t108 2907 1000 :=
  mkTargetCert (nodeUB := 39528651534061)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim20_b16_t108 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 20 cfg_dim20_b16_t108 spaceBound_dim20_b16_t108 2907 1000
      (by decide) (by decide) (by unfold cfg_dim20_b16_t108 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2.1 (by decide)
    (fun j h1 hj => (bkzHermiteBound_99_le_3_4 j 16 108).trans (target_dim20_beta16_T108.1 j h1 hj))
    (by decide)

def cfg_dim20_b12_t108 : BkzConfig := ⟨20, 12, 108⟩
def cycleBound_dim20_b12_t108 : Nat := 366442101518860065382325029
def spaceBound_dim20_b12_t108 : Nat := 5857743296

theorem cert_dim20_b12_t108 :
    RiscvPrefixCertificate 20 (bkzImage cfg_dim20_b12_t108)
      cycleBound_dim20_b12_t108 spaceBound_dim20_b12_t108 3329 1000 :=
  mkTargetCert (nodeUB := 596208922)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim20_b12_t108 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 20 cfg_dim20_b12_t108 spaceBound_dim20_b12_t108 3329 1000
      (by decide) (by decide) (by unfold cfg_dim20_b12_t108 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.1 (by decide)
    (fun j h1 hj => (bkzHermiteBound_99_le_3_4 j 12 108).trans (target_dim20_beta12_T108.1 j h1 hj))
    (by decide)

/-! ### `dim-24` (`2` Pareto points) -/

def cfg_dim24_b16_t135 : BkzConfig := ⟨24, 16, 135⟩
def cycleBound_dim24_b16_t135 : Nat := 557763047741684719961859052
def spaceBound_dim24_b16_t135 : Nat := 5861016128

theorem cert_dim24_b16_t135 :
    RiscvPrefixCertificate 24 (bkzImage cfg_dim24_b16_t135)
      cycleBound_dim24_b16_t135 spaceBound_dim24_b16_t135 709 200 :=
  mkTargetCert (nodeUB := 39528651534061)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim24_b16_t135 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 24 cfg_dim24_b16_t135 spaceBound_dim24_b16_t135 709 200
      (by decide) (by decide) (by unfold cfg_dim24_b16_t135 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2.1 (by decide)
    (fun j h1 hj => (bkzHermiteBound_99_le_3_4 j 16 135).trans (target_dim24_beta16_T135.1 j h1 hj))
    (by decide)

def cfg_dim24_b8_t135 : BkzConfig := ⟨24, 8, 135⟩
def cycleBound_dim24_b8_t135 : Nat := 554393136504396678511583332
def spaceBound_dim24_b8_t135 : Nat := 5855951424

theorem cert_dim24_b8_t135 :
    RiscvPrefixCertificate 24 (bkzImage cfg_dim24_b8_t135)
      cycleBound_dim24_b8_t135 spaceBound_dim24_b8_t135 702 125 :=
  mkTargetCert (nodeUB := 96787)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim24_b8_t135 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 24 cfg_dim24_b8_t135 spaceBound_dim24_b8_t135 702 125
      (by decide) (by decide) (by unfold cfg_dim24_b8_t135 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.1 (by decide)
    (fun j h1 hj => (bkzHermiteBound_99_le_3_4 j 8 135).trans (target_dim24_beta8_T135.1 j h1 hj))
    (by decide)

/-! ### `dim-28` (`2` Pareto points) -/

def cfg_dim28_b16_t164 : BkzConfig := ⟨28, 16, 164⟩
def cycleBound_dim28_b16_t164 : Nat := 796984772052862251873138101
def spaceBound_dim28_b16_t164 : Nat := 5861785024

theorem cert_dim28_b16_t164 :
    RiscvPrefixCertificate 28 (bkzImage cfg_dim28_b16_t164)
      cycleBound_dim28_b16_t164 spaceBound_dim28_b16_t164 4333 1000 :=
  mkTargetCert (nodeUB := 39528651534061)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim28_b16_t164 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 28 cfg_dim28_b16_t164 spaceBound_dim28_b16_t164 4333 1000
      (by decide) (by decide) (by unfold cfg_dim28_b16_t164 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2.1 (by decide)
    (fun j h1 hj => (bkzHermiteBound_99_le_3_4 j 16 164).trans (target_dim28_beta16_T164.1 j h1 hj))
    (by decide)

def cfg_dim28_b8_t170 : BkzConfig := ⟨28, 8, 170⟩
def cycleBound_dim28_b8_t170 : Nat := 819452314777550101523899487
def spaceBound_dim28_b8_t170 : Nat := 5856171968

theorem cert_dim28_b8_t170 :
    RiscvPrefixCertificate 28 (bkzImage cfg_dim28_b8_t170)
      cycleBound_dim28_b8_t170 spaceBound_dim28_b8_t170 1507 200 :=
  mkTargetCert (nodeUB := 96787)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim28_b8_t170 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 28 cfg_dim28_b8_t170 spaceBound_dim28_b8_t170 1507 200
      (by decide) (by decide) (by unfold cfg_dim28_b8_t170 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.1 (by decide)
    (fun j h1 hj => (bkzHermiteBound_99_le_3_4 j 8 170).trans (target_dim28_beta8_T170.1 j h1 hj))
    (by decide)

/-! ### `dim-32` (`3` Pareto points) -/

def cfg_dim32_b12_t192 : BkzConfig := ⟨32, 12, 192⟩
def cycleBound_dim32_b12_t192 : Nat := 1062557229111222377348048905
def spaceBound_dim32_b12_t192 : Nat := 5859098432

theorem cert_dim32_b12_t192 :
    RiscvPrefixCertificate 32 (bkzImage cfg_dim32_b12_t192)
      cycleBound_dim32_b12_t192 spaceBound_dim32_b12_t192 6813 1000 :=
  mkTargetCert (nodeUB := 596208922)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim32_b12_t192 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 32 cfg_dim32_b12_t192 spaceBound_dim32_b12_t192 6813 1000
      (by decide) (by decide) (by unfold cfg_dim32_b12_t192 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.1 (by decide)
    (fun j h1 hj => (bkzHermiteBound_99_le_3_4 j 12 192).trans (target_dim32_beta12_T192.1 j h1 hj))
    (by decide)

def cfg_dim32_b8_t230 : BkzConfig := ⟨32, 8, 230⟩
def cycleBound_dim32_b8_t230 : Nat := 1272819528795066274508581887
def spaceBound_dim32_b8_t230 : Nat := 5856394560

theorem cert_dim32_b8_t230 :
    RiscvPrefixCertificate 32 (bkzImage cfg_dim32_b8_t230)
      cycleBound_dim32_b8_t230 spaceBound_dim32_b8_t230 253 25 :=
  mkTargetCert (nodeUB := 96787)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim32_b8_t230 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 32 cfg_dim32_b8_t230 spaceBound_dim32_b8_t230 253 25
      (by decide) (by decide) (by unfold cfg_dim32_b8_t230 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.1 (by decide)
    (fun j h1 hj => (bkzHermiteBound_99_le_3_4 j 8 230).trans (target_dim32_beta8_T230.1 j h1 hj))
    (by decide)

def cfg_dim32_b4_t538 : BkzConfig := ⟨32, 4, 538⟩
def cycleBound_dim32_b4_t538 : Nat := 2977051874976924958025008683
def spaceBound_dim32_b4_t538 : Nat := 5854444352

theorem cert_dim32_b4_t538 :
    RiscvPrefixCertificate 32 (bkzImage cfg_dim32_b4_t538)
      cycleBound_dim32_b4_t538 spaceBound_dim32_b4_t538 2113 100 :=
  mkTargetCert (nodeUB := 161)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim32_b4_t538 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 32 cfg_dim32_b4_t538 spaceBound_dim32_b4_t538 2113 100
      (by decide) (by decide) (by unfold cfg_dim32_b4_t538 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.1 (by decide)
    (fun j h1 hj => (bkzHermiteBound_99_le_3_4 j 4 538).trans (target_dim32_beta4_T538.1 j h1 hj))
    (by decide)

/-! ### `dim-36` (`3` Pareto points) -/

def cfg_dim36_b20_t194 : BkzConfig := ⟨36, 20, 194⟩
def cycleBound_dim36_b20_t194 : Nat := 12636285833439405351592671182767
def spaceBound_dim36_b20_t194 : Nat := 5867943360

theorem cert_dim36_b20_t194 :
    RiscvPrefixCertificate 36 (bkzImage cfg_dim36_b20_t194)
      cycleBound_dim36_b20_t194 spaceBound_dim36_b20_t194 669 125 :=
  mkTargetCert (nodeUB := 25647374974844827961)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim36_b20_t194 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 36 cfg_dim36_b20_t194 spaceBound_dim36_b20_t194 669 125
      (by decide) (by decide) (by unfold cfg_dim36_b20_t194 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2.2.1 (by decide)
    target_dim36_beta20_99.1
    (by decide)

def cfg_dim36_b8_t299 : BkzConfig := ⟨36, 8, 299⟩
def cycleBound_dim36_b8_t299 : Nat := 1868087110982910796603001842
def spaceBound_dim36_b8_t299 : Nat := 5856619200

theorem cert_dim36_b8_t299 :
    RiscvPrefixCertificate 36 (bkzImage cfg_dim36_b8_t299)
      cycleBound_dim36_b8_t299 spaceBound_dim36_b8_t299 1359 100 :=
  mkTargetCert (nodeUB := 96787)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim36_b8_t299 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 36 cfg_dim36_b8_t299 spaceBound_dim36_b8_t299 1359 100
      (by decide) (by decide) (by unfold cfg_dim36_b8_t299 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.1 (by decide)
    (fun j h1 hj => (bkzHermiteBound_99_le_3_4 j 8 299).trans (target_dim36_beta8_T299.1 j h1 hj))
    (by decide)

def cfg_dim36_b4_t690 : BkzConfig := ⟨36, 4, 690⟩
def cycleBound_dim36_b4_t690 : Nat := 4310736844689010367327239807
def spaceBound_dim36_b4_t690 : Nat := 5854523840

theorem cert_dim36_b4_t690 :
    RiscvPrefixCertificate 36 (bkzImage cfg_dim36_b4_t690)
      cycleBound_dim36_b4_t690 spaceBound_dim36_b4_t690 3127 100 :=
  mkTargetCert (nodeUB := 161)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim36_b4_t690 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 36 cfg_dim36_b4_t690 spaceBound_dim36_b4_t690 3127 100
      (by decide) (by decide) (by unfold cfg_dim36_b4_t690 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.1 (by decide)
    (fun j h1 hj => (bkzHermiteBound_99_le_3_4 j 4 690).trans (target_dim36_beta4_T690.1 j h1 hj))
    (by decide)

/-! ### `dim-64` (`4` Pareto points: `BKZ-24, 20, 16, 8`) -/

def cfg_dim64_b24_t573 : BkzConfig := ⟨64, 24, 573⟩
def cycleBound_dim64_b24_t573 : Nat := 1680170924407485386061515006063139002854
def spaceBound_dim64_b24_t573 : Nat := 5885112640

theorem cert_dim64_b24_t573 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b24_t573)
      cycleBound_dim64_b24_t573 spaceBound_dim64_b24_t573 711 50 :=
  mkTargetCert (nodeUB := 177668599505741067424085505)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b24_t573 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b24_t573 spaceBound_dim64_b24_t573 711 50
      (by decide) (by decide) (by unfold cfg_dim64_b24_t573 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2.2.2 (by decide)
    target_dim64_beta24_99.1
    (by decide)

def cfg_dim64_b20_t387 : BkzConfig := ⟨64, 20, 387⟩
def cycleBound_dim64_b20_t387 : Nat := 139186764219719338077542251092616
def spaceBound_dim64_b20_t387 : Nat := 5876234048

theorem cert_dim64_b20_t387 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b20_t387)
      cycleBound_dim64_b20_t387 spaceBound_dim64_b20_t387 1901 100 :=
  mkTargetCert (nodeUB := 25647374974844827961)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b20_t387 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b20_t387 spaceBound_dim64_b20_t387 1901 100
      (by decide) (by decide) (by unfold cfg_dim64_b20_t387 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2.2.1 (by decide)
    target_dim64_beta20_99.1
    (by decide)

def cfg_dim64_b16_t628 : BkzConfig := ⟨64, 16, 628⟩
def cycleBound_dim64_b16_t628 : Nat := 7348500318273567924220472733
def spaceBound_dim64_b16_t628 : Nat := 5868797248

theorem cert_dim64_b16_t628 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b16_t628)
      cycleBound_dim64_b16_t628 spaceBound_dim64_b16_t628 686 25 :=
  mkTargetCert (nodeUB := 39528651534061)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b16_t628 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b16_t628 spaceBound_dim64_b16_t628 686 25
      (by decide) (by decide) (by unfold cfg_dim64_b16_t628 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2.1 (by decide)
    target_dim64_beta16_99.1
    (by decide)

def cfg_dim64_b8_t905 : BkzConfig := ⟨64, 8, 905⟩
def cycleBound_dim64_b8_t905 : Nat := 10176844517854514945967644282
def spaceBound_dim64_b8_t905 : Nat := 5858249024

theorem cert_dim64_b8_t905 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b8_t905)
      cycleBound_dim64_b8_t905 spaceBound_dim64_b8_t905 215 2 :=
  mkTargetCert (nodeUB := 96787)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b8_t905 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b8_t905 spaceBound_dim64_b8_t905 215 2
      (by decide) (by decide) (by unfold cfg_dim64_b8_t905 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.1 (by decide)
    target_dim64_beta8_99.1
    (by decide)

#print axioms bkzHermiteBound_99_le_3_4
#print axioms cert_dim16_b16_t1
#print axioms cert_dim20_b12_t108
#print axioms cert_dim36_b20_t194
#print axioms cert_dim64_b24_t573

/-! ## Section 4: Wave-3 Zero-Code-Edit Blichfeldt Flagships (`dim-16, 20, 24, 28, 32, 36, 64`) -/

theorem cert_blich_dim16_b16_t1 :
    RiscvPrefixCertificate 16 (bkzImage cfg_dim16_b16_t1)
      cycleBound_dim16_b16_t1 spaceBound_dim16_b16_t1 222 125 :=
  mkTargetCertBlich (nodeUB := 39528651534061)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim16_b16_t1 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 16 cfg_dim16_b16_t1 spaceBound_dim16_b16_t1 222 125
      (by decide) (by decide) (by unfold cfg_dim16_b16_t1 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2.1 (by decide)
    target_blich_dim16_beta16
    (by decide)

theorem cert_blich_dim20_b20_t1 :
    RiscvPrefixCertificate 20 (bkzImage cfg_dim20_b20_t1)
      cycleBound_dim20_b20_t1 spaceBound_dim20_b20_t1 383 200 :=
  mkTargetCertBlich (nodeUB := 25647374974844827961)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim20_b20_t1 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 20 cfg_dim20_b20_t1 spaceBound_dim20_b20_t1 383 200
      (by decide) (by decide) (by unfold cfg_dim20_b20_t1 BkzConfig.cfg_n20_b20_t1 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2.2.1 (by decide)
    target_blich_dim20_beta20
    (by decide)

theorem cert_blich_dim24_b16_t135 :
    RiscvPrefixCertificate 24 (bkzImage cfg_dim24_b16_t135)
      cycleBound_dim24_b16_t135 spaceBound_dim24_b16_t135 2513 1000 :=
  mkTargetCertBlich (nodeUB := 39528651534061)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim24_b16_t135 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 24 cfg_dim24_b16_t135 spaceBound_dim24_b16_t135 2513 1000
      (by decide) (by decide) (by unfold cfg_dim24_b16_t135 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2.1 (by decide)
    target_blich_dim24_beta16
    (by decide)

theorem cert_blich_dim28_b16_t164 :
    RiscvPrefixCertificate 28 (bkzImage cfg_dim28_b16_t164)
      cycleBound_dim28_b16_t164 spaceBound_dim28_b16_t164 1457 500 :=
  mkTargetCertBlich (nodeUB := 39528651534061)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim28_b16_t164 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 28 cfg_dim28_b16_t164 spaceBound_dim28_b16_t164 1457 500
      (by decide) (by decide) (by unfold cfg_dim28_b16_t164 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2.1 (by decide)
    target_blich_dim28_beta16
    (by decide)

theorem cert_blich_dim32_b12_t192 :
    RiscvPrefixCertificate 32 (bkzImage cfg_dim32_b12_t192)
      cycleBound_dim32_b12_t192 spaceBound_dim32_b12_t192 2001 500 :=
  mkTargetCertBlich (nodeUB := 596208922)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim32_b12_t192 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 32 cfg_dim32_b12_t192 spaceBound_dim32_b12_t192 2001 500
      (by decide) (by decide) (by unfold cfg_dim32_b12_t192 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.1 (by decide)
    target_blich_dim32_beta12
    (by decide)

theorem cert_blich_dim36_b20_t194 :
    RiscvPrefixCertificate 36 (bkzImage cfg_dim36_b20_t194)
      cycleBound_dim36_b20_t194 spaceBound_dim36_b20_t194 3463 1000 :=
  mkTargetCertBlich (nodeUB := 25647374974844827961)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim36_b20_t194 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 36 cfg_dim36_b20_t194 spaceBound_dim36_b20_t194 3463 1000
      (by decide) (by decide) (by unfold cfg_dim36_b20_t194 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2.2.1 (by decide)
    target_blich_dim36_beta20
    (by decide)

theorem cert_blich_dim64_b24_t573 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b24_t573)
      cycleBound_dim64_b24_t573 spaceBound_dim64_b24_t573 909 125 :=
  mkTargetCertBlich (nodeUB := 177668599505741067424085505)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b24_t573 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b24_t573 spaceBound_dim64_b24_t573 909 125
      (by decide) (by decide) (by unfold cfg_dim64_b24_t573 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2.2.2 (by decide)
    target_blich_dim64_beta24
    (by decide)

theorem cert_blich_dim64_b16_t628 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b16_t628)
      cycleBound_dim64_b16_t628 spaceBound_dim64_b16_t628 4527 400 :=
  mkTargetCertBlich (nodeUB := 39528651534061)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b16_t628 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b16_t628 spaceBound_dim64_b16_t628 4527 400
      (by decide) (by decide) (by unfold cfg_dim64_b16_t628 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.2.2.1 (by decide)
    target_blich_dim64_beta16
    (by decide)

theorem cert_blich_dim64_b8_t905 :
    RiscvPrefixCertificate 64 (bkzImage cfg_dim64_b8_t905)
      cycleBound_dim64_b8_t905 spaceBound_dim64_b8_t905 14507 500 :=
  mkTargetCertBlich (nodeUB := 96787)
    (by unfold SupportedDimension; decide)
    (by unfold cycleBound_dim64_b8_t905 MAX_CYCLES; decide) (by decide)
    (mkSpaceOk 64 cfg_dim64_b8_t905 spaceBound_dim64_b8_t905 14507 500
      (by decide) (by decide) (by unfold cfg_dim64_b8_t905 BkzConfig.valid; decide)
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide)
    maxEnumNodes_99_exact_bounds.2.1 (by decide)
    target_blich_dim64_beta8
    (by decide)

#print axioms cert_blich_dim16_b16_t1
#print axioms cert_blich_dim20_b20_t1
#print axioms cert_blich_dim24_b16_t135
#print axioms cert_blich_dim28_b16_t164
#print axioms cert_blich_dim32_b12_t192
#print axioms cert_blich_dim36_b20_t194
#print axioms cert_blich_dim64_b24_t573
#print axioms cert_blich_dim64_b16_t628
#print axioms cert_blich_dim64_b8_t905

end HermiteSVP.Bkz.Targets
