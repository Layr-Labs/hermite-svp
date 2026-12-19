import Submission.Bkz.BkzInsertExecution
import Submission.Bkz.BkzCoroutineExecution
import Submission.BkzMath.BkzCertTable
import Submission.BkzMath.Blichfeldt
import Submission.CellRiscv64

/-!
# End-to-End RV64IM BKZ Certificates (`BkzInsertExecution` + `BkzCoroutineExecution` + `BkzCertTable`)

Wires `HermiteSVP.Bkz.InsertExecution.bkz_insert_and_reenter_at` into
`HermiteSVP.Bkz.CoroutineExecution.InsertSpec` with zero `sorry`, zero `native_decide`,
and standard axioms only (`[propext, Classical.choice, Quot.sound]`), and instantiates
tight per-target `(W, S, γ)` `RiscvPrefixCertificate` theorems for all 9 Wave-1A targets
across `dim-4`, `dim-8`, `dim-12`, `dim-16`, and `dim-20`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 800000

namespace HermiteSVP.Bkz.Certificate

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Encode HermiteSVP.Bkz.Layout
open HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
open HermiteSVP.Bkz.EnumWeights HermiteSVP.Bkz.EnumExecution
open HermiteSVP.Bkz.InsertExecution HermiteSVP.Bkz.CoroutineExecution

/-! ## Section 1: Structural Glue (`InsertExecution` → `CoroutineExecution.InsertSpec`) -/

private theorem euclidPairStep_eq {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k) (a c : Nat) :
    InsertExecution.euclidPairStep b i j a c = euclideanPairStep b i j a c := rfl

private theorem euclidPairLoop_eq {k : Nat} (b : Hex.Matrix Int k k) (i j : Fin k) (a c fuel : Nat) :
    InsertExecution.euclidPairLoop b i j a c fuel = euclideanPairLoop b i j a c fuel := by
  induction fuel generalizing b a c with
  | zero => rfl
  | succ fuel ih =>
    unfold InsertExecution.euclidPairLoop euclideanPairLoop
    split_ifs
    · rfl
    · rw [euclidPairStep_eq]; exact ih _ _ _

private theorem negateNegRowsAux_eq {k s : Nat} (start : Nat) (hstop : start + s ≤ k)
    (z : Fin s → Int) (m : Nat) (hm : m ≤ s) (b : Hex.Matrix Int k k) :
    InsertExecution.negateNegRowsAux start hstop z m hm b =
      HermiteSVP.Bkz.negateNegRowsAux start hstop z m hm b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold InsertExecution.negateNegRowsAux HermiteSVP.Bkz.negateNegRowsAux
    rw [ih (by omega)]

private theorem euclidSweep_eq {k s : Nat} (start : Nat) (hstop : start + s ≤ k)
    (j : Nat) (hj : j < s) (b : Hex.Matrix Int k k) (z : Fin s → Nat) :
    InsertExecution.euclidSweep start hstop pairFuel j hj b z =
      euclideanSweep start hstop j hj b z := by
  induction j generalizing b z with
  | zero => rfl
  | succ j ih =>
    unfold InsertExecution.euclidSweep euclideanSweep
    dsimp only
    rw [euclidPairLoop_eq]
    exact ih (by omega) _ _

theorem euclidInsert_eq_euclideanInsert {k : Nat} (b : Hex.Matrix Int k k)
    (start stop : Nat) (z : Fin (stop - start) → Int) :
    InsertExecution.euclidInsert pairFuel b start stop z = euclideanInsert b start stop z := by
  unfold InsertExecution.euclidInsert euclideanInsert
  split_ifs with h
  · dsimp only
    rw [negateNegRowsAux_eq]
    exact congrArg Prod.fst (euclidSweep_eq start _ (stop - start - 1) _ _ _)
  · rfl

private theorem sweepSum_eq_finSum {s : Nat} (f : Fin s → Nat) :
    ∀ m (hm : m ≤ s), InsertExecution.sweepSum s f m = ∑ u : Fin m, f ⟨u.val, by omega⟩ := by
  intro m
  induction m with
  | zero => intro _; simp [InsertExecution.sweepSum]
  | succ m ih =>
    intro hm
    rw [InsertExecution.sweepSum, Fin.sum_univ_castSucc, ih (by omega)]
    have hlt : m < s := by omega
    simp only [hlt, ↓reduceDIte, Fin.val_castSucc, Fin.val_last]

theorem sweepSum_zAbs_eq_sum {s : Nat} (z : Fin s → Int) :
    InsertExecution.sweepSum s (InsertExecution.zAbs z) s = ∑ u : Fin s, (z u).natAbs := by
  rw [sweepSum_eq_finSum (InsertExecution.zAbs z) s le_rfl]
  rfl

/-- Instantiates `CoroutineExecution.InsertSpec` directly from the compiled
`InsertExecution.bkz_insert_and_reenter_at` theorem. -/
theorem insertSpec_of_access {cfg : BkzConfig} {regions : Option MemoryRegions}
    {heap k : Nat} (hcfg : cfg.valid) (hk1 : 1 ≤ k) (hkn : k ≤ 128)
    (acc : BkzAccess cfg (bkzImage cfg) regions heap) :
    InsertSpec cfg regions heap k := by
  refine ⟨?_⟩
  intro tour pos s B0 pairCap hs1 hsβ hstop b z hB0 hEntryFit hSumBound hPairCap
    baseCells words hbasis hbestZ s0 hpc0 hbase0 hdim0 hslotK hslotTour hslotPos hslotS
    hBaseReal0 hWords0
  have hsum_eq := sweepSum_zAbs_eq_sum z
  have hB0' : ∀ u : Fin s, RowEntryLe b ⟨pos + u.val, by omega⟩ B0 := fun u col => hB0 u col
  have hEntryFit' : max 1 (InsertExecution.sweepSum s (InsertExecution.zAbs z) s) * B0 < 2 ^ (32 * 2) := by
    rw [hsum_eq]; exact hEntryFit
  have hSumBound' : InsertExecution.sweepSum s (InsertExecution.zAbs z) s < 2 ^ 60 := by
    rw [hsum_eq]; exact hSumBound
  have hPairCap' : ∀ c ≤ InsertExecution.sweepSum s (InsertExecution.zAbs z) s, pairFuel c ≤ pairCap := by
    intro c hc; rw [hsum_eq] at hc; exact hPairCap c hc
  have hFuelTerm : ∀ (M : Hex.Matrix Int k k) (i j : Fin k) (a c : Nat),
      c ≤ InsertExecution.sweepSum s (InsertExecution.zAbs z) s →
      (InsertExecution.euclidPairLoop M i j a c (pairFuel c)).2.2 = 0 := by
    intro M i j a c _
    rw [euclidPairLoop_eq]
    exact euclideanPairLoop_pairFuel_terminates M i j a c
  obtain ⟨t, st, cy, bc', w', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    bkz_insert_and_reenter_at hcfg hk1 hkn hs1 hsβ hstop b z pairFuel
      hB0' hEntryFit' hSumBound' hPairCap' hFuelTerm hbasis hbestZ (bkzBlockSlices cfg)
      s0 hpc0 hbase0 hdim0 hslotK hslotTour hslotPos hslotS hBaseReal0 hWords0 acc
  refine ⟨t, st, cy, bc', w', h1, h2, h3, h4, h5, h6, ?_, h8, h9, h10, h11, h12, h13, h14, h15⟩
  intro i j
  have hij := h7 i j
  rw [euclidInsert_eq_euclideanInsert] at hij
  exact hij

/-! ## Section 2: Tight Per-Target Cycle & Space Bounds + Master Wave-1A Instantiator -/

/-- Closed-form upper bound on `CellRiscv64.coreBudget` via `CellRiscv64.final_room`. -/
def coreBudgetUpper : Nat := 14098232919935083276

/-- Closed-form upper bound on `CapacityBudget.initCap + CellOuter64.nativeBudget`. -/
def lllBudgetUpper : Nat := 14098232919933083276

theorem coreBudget_le_upper : CellRiscv64.coreBudget ≤ coreBudgetUpper :=
  Nat.le_sub_of_add_le CellRiscv64.final_room

theorem lllBudget_le_upper : CapacityBudget.initCap + CellOuter64.nativeBudget ≤ lllBudgetUpper :=
  Nat.le_sub_of_add_le coreBudget_le_upper

/-- Exact `⌊2 * √(2^u)⌋ + 1` lookup table for `u < 12` (zero kernel `Nat.sqrt` reduction!). -/
def branch2Exact : Nat → Nat
  | 0 => 3 | 1 => 3 | 2 => 5 | 3 => 6 | 4 => 9 | 5 => 12
  | 6 => 17 | 7 => 23 | 8 => 33 | 9 => 46 | 10 => 65 | 11 => 91 | _ => 0

/-- Pure-`Nat` closed-form evaluator matching `maxEnumNodes 2 s` identically for `s ≤ 12`. -/
def maxEnumNodes2Fast : Nat → Nat
  | 0 => 1
  | u + 1 => 1 + branch2Exact u * maxEnumNodes2Fast u

private theorem levelBranchBound_two_le_exact (u : Nat) (hu : u < 12) :
    levelBranchBound 2 u ≤ branch2Exact u := by
  unfold levelBranchBound
  have hnum : ((2 : Rat).num).toNat = 2 := by norm_num
  have hden : (2 : Rat).den = 1 := by norm_num
  rw [hnum, hden, one_pow, Nat.div_one]
  have hlt : ∀ m : Nat, 4 * 2 ^ u < m * m → Nat.sqrt (4 * 2 ^ u) + 1 ≤ m := fun m hm =>
    Nat.succ_le_of_lt (Nat.sqrt_lt.mpr hm)
  apply hlt
  interval_cases u <;> decide

theorem maxEnumNodes_two_le_fast (s : Nat) (hs : s ≤ 12) :
    maxEnumNodes 2 s ≤ maxEnumNodes2Fast s := by
  induction s with
  | zero => exact le_rfl
  | succ u ih =>
    rw [show maxEnumNodes 2 (u + 1) = 1 + levelBranchBound 2 u * maxEnumNodes 2 u from rfl,
      show maxEnumNodes2Fast (u + 1) = 1 + branch2Exact u * maxEnumNodes2Fast u from rfl]
    exact Nat.add_le_add_left
      (Nat.mul_le_mul (levelBranchBound_two_le_exact u (by omega)) (ih (by omega))) 1

/-- Tight pure-`Nat` upper bound on `bkzCycleBound cfg` (exact substitution of
`coreBudgetUpper`, `lllBudgetUpper`, and `maxEnumNodes2Fast cfg.beta`). -/
def bkzCycleBoundTight (cfg : BkzConfig) : Nat :=
  let enumC := blk03CyclesBound cfg + blk04CyclesBound cfg +
    3 * enumNodeCycles cfg * maxEnumNodes2Fast cfg.beta + 64
  let stepC := enumC + bkzInsertCyclesBound cfg + lllBudgetUpper + 100
  coreBudgetUpper + cfg.tours * ((cfg.maxDim - 1) * stepC + 30) + 10100

theorem bkzCycleBound_le_tight (cfg : BkzConfig) (hβ12 : cfg.beta ≤ 12) :
    bkzCycleBound cfg ≤ bkzCycleBoundTight cfg := by
  unfold bkzCycleBound bkzCycleBoundTight bkzStepCyclesBound enumCyclesBound
  dsimp only
  have henum :
      blk03CyclesBound cfg + blk04CyclesBound cfg +
        3 * enumNodeCycles cfg * maxEnumNodes 2 cfg.beta + 64 ≤
      blk03CyclesBound cfg + blk04CyclesBound cfg +
        3 * enumNodeCycles cfg * maxEnumNodes2Fast cfg.beta + 64 :=
    Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (maxEnumNodes_two_le_fast cfg.beta hβ12)) _) 64
  have hstep :
      (blk03CyclesBound cfg + blk04CyclesBound cfg +
        3 * enumNodeCycles cfg * maxEnumNodes 2 cfg.beta + 64) +
        bkzInsertCyclesBound cfg + CapacityBudget.initCap + CellOuter64.nativeBudget + 100 ≤
      (blk03CyclesBound cfg + blk04CyclesBound cfg +
        3 * enumNodeCycles cfg * maxEnumNodes2Fast cfg.beta + 64) +
        bkzInsertCyclesBound cfg + lllBudgetUpper + 100 := by
    rw [Nat.add_assoc _ CapacityBudget.initCap CellOuter64.nativeBudget]
    exact Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add_right henum _) lllBudget_le_upper) 100
  have hmul1 := Nat.mul_le_mul_left (cfg.maxDim - 1) hstep
  have hmul2 := Nat.mul_le_mul_left cfg.tours (Nat.add_le_add_right hmul1 30)
  exact Nat.add_le_add_right (Nat.add_le_add coreBudget_le_upper hmul2) 10100

/-- Monotonicity of `postInsertBoundCheck` in precision cutoff `p`: checking at `p = n`
suffices for all `p ≤ n`. -/
theorem postInsertBoundCheck_mono_p {p₁ p₂ k beta entryLimit : Nat}
    (hp : p₁ ≤ p₂) (h : postInsertBoundCheck p₂ k beta entryLimit = true) :
    postInsertBoundCheck p₁ k beta entryLimit = true := by
  unfold postInsertBoundCheck at h ⊢
  have hbits : riscvDimensionEntryBits p₁ ≤ riscvDimensionEntryBits p₂ := by
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    have hceil : p₁ ⌈/⌉ 4 ≤ p₂ ⌈/⌉ 4 :=
      (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).mpr
        (hp.trans ((ceilDiv_le_iff_le_mul (by decide : 0 < 4)).mp le_rfl))
    omega
  have hpow : (2 ^ riscvDimensionEntryBits p₁) ^ 2 ≤ (2 ^ riscvDimensionEntryBits p₂) ^ 2 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) hbits) 2
  have h2_lt :
      min k beta * min k beta * 9 ^ (min k beta - 1) * 2 ^ (k - 1) * k *
          (2 ^ riscvDimensionEntryBits p₂) ^ 2 <
        2 ^ (min k beta - 1) * entryLimit ^ 2 := of_decide_eq_true h
  exact decide_eq_true (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) h2_lt)

/-- Unified instantiator for any Wave-1A (`δ = 3/4`, `< 2^48`, `β ≤ 12`) BKZ target. -/
theorem bkz_wave1A_certificate
    (cfg : BkzConfig) (W S gammaNum gammaDen : Nat)
    (hcfg : cfg.valid) (hβ2 : 2 ≤ cfg.beta) (hβ12 : cfg.beta ≤ 12)
    (htours1 : 1 ≤ cfg.tours) (htours33 : cfg.tours < 2 ^ 33)
    (hW_tight : bkzCycleBoundTight cfg ≤ W) (hW_max : W ≤ MAX_CYCLES)
    (hS_tight : bkzSpaceBound cfg ≤ S) (hS_max : S < 2 ^ 40)
    (hgamma_pos : 0 < gammaNum ∧ 0 < gammaDen)
    (hgamma_lim : gammaNum ≤ 2 ^ 32 * gammaDen)
    (htarget :
      (∀ k, 1 ≤ k → k ≤ cfg.maxDim →
        bkzHermiteBound gammaBarRatFine (3 / 4) k cfg.beta cfg.tours ≤
          (gammaNum : ℝ) / (gammaDen : ℝ)) ∧
      (∀ k, 1 ≤ k → k ≤ cfg.maxDim → postInsertBoundCheck cfg.maxDim k cfg.beta (2 ^ 48) = true)) :
    RiscvPrefixCertificate cfg.maxDim (bkzImage cfg) W S gammaNum gammaDen := by
  have hW_room : bkzCycleBound cfg ≤ W := (bkzCycleBound_le_tight cfg hβ12).trans hW_tight
  have hmax128 : cfg.maxDim ≤ 128 := hcfg.2.1
  have hβ128 : cfg.beta ≤ 128 := by omega
  exact bkz_certificate_of_insertSpec cfg hcfg hβ2 (by omega) htours1 htours33 W S gammaNum gammaDen
    hW_room hW_max hS_tight hS_max hgamma_pos hgamma_lim
    (fun p k hk2 hkp hp =>
      postInsertBoundCheck_mono_p hp (htarget.2 k (by omega) (hkp.trans hp)))
    htarget.1
    (fun p k hk2 hkp hp =>
      insertSpec_of_access hcfg (by omega) (by omega)
        (bkzAccess_of_layout cfg hβ128 p k S gammaNum gammaDen (by omega) (by omega)
          hgamma_pos.2 hgamma_lim hS_tight hS_max))

/-- Unified Blichfeldt instantiator for any Wave-1A (`δ = 3/4`, `< 2^48`, `β ≤ 12`) BKZ target. -/
theorem bkz_wave1A_certificate_blich
    (cfg : BkzConfig) (W S gammaNum gammaDen : Nat)
    (hcfg : cfg.valid) (hβ2 : 2 ≤ cfg.beta) (hβ12 : cfg.beta ≤ 12)
    (htours1 : 1 ≤ cfg.tours) (htours33 : cfg.tours < 2 ^ 33)
    (hW_tight : bkzCycleBoundTight cfg ≤ W) (hW_max : W ≤ MAX_CYCLES)
    (hS_tight : bkzSpaceBound cfg ≤ S) (hS_max : S < 2 ^ 40)
    (hgamma_pos : 0 < gammaNum ∧ 0 < gammaDen)
    (hgamma_lim : gammaNum ≤ 2 ^ 32 * gammaDen)
    (hgamma : ∀ k, 1 ≤ k → k ≤ cfg.maxDim →
      bkzHermiteBound gammaBarRatBlich (3 / 4) k cfg.beta cfg.tours ≤
        (gammaNum : ℝ) / (gammaDen : ℝ))
    (hpost : ∀ k, 1 ≤ k → k ≤ cfg.maxDim → postInsertBoundCheck cfg.maxDim k cfg.beta (2 ^ 48) = true) :
    RiscvPrefixCertificate cfg.maxDim (bkzImage cfg) W S gammaNum gammaDen := by
  have hW_room : bkzCycleBound cfg ≤ W := (bkzCycleBound_le_tight cfg hβ12).trans hW_tight
  have hmax128 : cfg.maxDim ≤ 128 := hcfg.2.1
  have hβ128 : cfg.beta ≤ 128 := by omega
  exact bkz_certificate_of_insertSpec_gen cfg hcfg hβ2 (by omega) htours1 htours33 W S gammaNum gammaDen
    hW_room hW_max hS_tight hS_max hgamma_pos hgamma_lim
    (fun p k hk2 hkp hp =>
      postInsertBoundCheck_mono_p hp (hpost k (by omega) (hkp.trans hp)))
    (fun _hk1 hkn bas hdet bOut hrun =>
      bkzRunRel_hermiteShortVector_blich hkn (by omega) htours1 gammaNum gammaDen hgamma bas hdet bOut hrun)
    (fun p k hk2 hkp hp =>
      insertSpec_of_access hcfg (by omega) (by omega)
        (bkzAccess_of_layout cfg hβ128 p k S gammaNum gammaDen (by omega) (by omega)
          hgamma_pos.2 hgamma_lim hS_tight hS_max))

/-! ## Section 3: Concrete Wave-1A Target Table (All 9 Targets, Tight Pareto `(W, S, γ)`) -/

def cfg_dim4_beta4_T1    : BkzConfig := ⟨4, 4, 1⟩
def cfg_dim4_beta3_T10   : BkzConfig := ⟨4, 3, 10⟩
def cfg_dim8_beta8_T1    : BkzConfig := ⟨8, 8, 1⟩
def cfg_dim8_beta4_T32   : BkzConfig := ⟨8, 4, 32⟩
def cfg_dim12_beta12_T1  : BkzConfig := ⟨12, 12, 1⟩
def cfg_dim12_beta6_T56  : BkzConfig := ⟨12, 6, 56⟩
def cfg_dim16_beta8_T81  : BkzConfig := ⟨16, 8, 81⟩
def cfg_dim20_beta8_T108 : BkzConfig := ⟨20, 8, 108⟩
def cfg_dim20_beta4_T195 : BkzConfig := ⟨20, 4, 195⟩

def W_dim4_beta4_T1    : Nat := 56392931679990097728
def S_dim4_beta4_T1    : Nat := 469968448

def W_dim4_beta3_T10   : Nat := 437045220518329356606
def S_dim4_beta3_T10   : Nat := 469813184

def W_dim8_beta8_T1    : Nat := 112785970550026440668
def S_dim8_beta8_T1    : Nat := 470753344

def W_dim8_beta4_T32   : Nat := 3172102407037965178624
def S_dim8_beta4_T32   : Nat := 469968448

def W_dim12_beta12_T1  : Nat := 4261051269352479046460
def S_dim12_beta12_T1  : Nat := 471800384

def W_dim12_beta6_T56  : Nat := 8698609750552894938352
def S_dim12_beta6_T56  : Nat := 470328128

def W_dim16_beta8_T81  : Nat := 17143512339017670924396
def S_dim16_beta8_T81  : Nat := 470792768

def W_dim20_beta8_T108 : Nat := 28943826773969126292384
def S_dim20_beta8_T108 : Nat := 470920896

def W_dim20_beta4_T195 : Nat := 52248051205501043281056
def S_dim20_beta4_T195 : Nat := 470018496

/-- Wave-1A Tier 1 Anchor: `dim-4`, `BKZ-4`, `T = 1`, `γ = 671 / 500` (`1.3420`). -/
theorem cert_dim4_beta4_T1 :
    RiscvPrefixCertificate 4 (bkzImage cfg_dim4_beta4_T1) W_dim4_beta4_T1 S_dim4_beta4_T1 671 500 :=
  bkz_wave1A_certificate cfg_dim4_beta4_T1 W_dim4_beta4_T1 S_dim4_beta4_T1 671 500
    (by unfold BkzConfig.valid; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    target_dim4_beta4_T1

/-- Wave-1A: `dim-4`, `BKZ-3`, `T = 10`, `γ = 351 / 250` (`1.4040`, lower `S`). -/
theorem cert_dim4_beta3_T10 :
    RiscvPrefixCertificate 4 (bkzImage cfg_dim4_beta3_T10) W_dim4_beta3_T10 S_dim4_beta3_T10 351 250 :=
  bkz_wave1A_certificate cfg_dim4_beta3_T10 W_dim4_beta3_T10 S_dim4_beta3_T10 351 250
    (by unfold BkzConfig.valid; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    target_dim4_beta3_T10

/-- Wave-1A: `dim-8`, `BKZ-8`, `T = 1`, `γ = 1679 / 1000` (`1.6790`). -/
theorem cert_dim8_beta8_T1 :
    RiscvPrefixCertificate 8 (bkzImage cfg_dim8_beta8_T1) W_dim8_beta8_T1 S_dim8_beta8_T1 1679 1000 :=
  bkz_wave1A_certificate cfg_dim8_beta8_T1 W_dim8_beta8_T1 S_dim8_beta8_T1 1679 1000
    (by unfold BkzConfig.valid; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    target_dim8_beta8_T1

/-- Wave-1A: `dim-8`, `BKZ-4`, `T = 32`, `γ = 2019 / 1000` (`2.0190`, lower `S`). -/
theorem cert_dim8_beta4_T32 :
    RiscvPrefixCertificate 8 (bkzImage cfg_dim8_beta4_T32) W_dim8_beta4_T32 S_dim8_beta4_T32 2019 1000 :=
  bkz_wave1A_certificate cfg_dim8_beta4_T32 W_dim8_beta4_T32 S_dim8_beta4_T32 2019 1000
    (by unfold BkzConfig.valid; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    target_dim8_beta4_T32

/-- Wave-1A: `dim-12`, `BKZ-12`, `T = 1`, `γ = 1953 / 1000` (`1.9530`). -/
theorem cert_dim12_beta12_T1 :
    RiscvPrefixCertificate 12 (bkzImage cfg_dim12_beta12_T1) W_dim12_beta12_T1 S_dim12_beta12_T1 1953 1000 :=
  bkz_wave1A_certificate cfg_dim12_beta12_T1 W_dim12_beta12_T1 S_dim12_beta12_T1 1953 1000
    (by unfold BkzConfig.valid; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    target_dim12_beta12_T1

/-- Wave-1A: `dim-12`, `BKZ-6`, `T = 56`, `γ = 322 / 125` (`2.5760`, lower `S`). -/
theorem cert_dim12_beta6_T56 :
    RiscvPrefixCertificate 12 (bkzImage cfg_dim12_beta6_T56) W_dim12_beta6_T56 S_dim12_beta6_T56 322 125 :=
  bkz_wave1A_certificate cfg_dim12_beta6_T56 W_dim12_beta6_T56 S_dim12_beta6_T56 322 125
    (by unfold BkzConfig.valid; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    target_dim12_beta6_T56

/-- Wave-1A: `dim-16`, `BKZ-8`, `T = 81`, `γ = 391 / 125` (`3.1280`). -/
theorem cert_dim16_beta8_T81 :
    RiscvPrefixCertificate 16 (bkzImage cfg_dim16_beta8_T81) W_dim16_beta8_T81 S_dim16_beta8_T81 391 125 :=
  bkz_wave1A_certificate cfg_dim16_beta8_T81 W_dim16_beta8_T81 S_dim16_beta8_T81 391 125
    (by unfold BkzConfig.valid; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    target_dim16_beta8_T81

/-- Wave-1A: `dim-20`, `BKZ-8`, `T = 108`, `γ = 4187 / 1000` (`4.1870`). -/
theorem cert_dim20_beta8_T108 :
    RiscvPrefixCertificate 20 (bkzImage cfg_dim20_beta8_T108) W_dim20_beta8_T108 S_dim20_beta8_T108 4187 1000 :=
  bkz_wave1A_certificate cfg_dim20_beta8_T108 W_dim20_beta8_T108 S_dim20_beta8_T108 4187 1000
    (by unfold BkzConfig.valid; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    target_dim20_beta8_T108

/-- Wave-1A: `dim-20`, `BKZ-4`, `T = 195`, `γ = 6523 / 1000` (`6.5230`, lower `S`). -/
theorem cert_dim20_beta4_T195 :
    RiscvPrefixCertificate 20 (bkzImage cfg_dim20_beta4_T195) W_dim20_beta4_T195 S_dim20_beta4_T195 6523 1000 :=
  bkz_wave1A_certificate cfg_dim20_beta4_T195 W_dim20_beta4_T195 S_dim20_beta4_T195 6523 1000
    (by unfold BkzConfig.valid; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    target_dim20_beta4_T195

#print axioms insertSpec_of_access
#print axioms bkz_wave1A_certificate
#print axioms cert_dim4_beta4_T1
#print axioms cert_dim4_beta3_T10
#print axioms cert_dim8_beta8_T1
#print axioms cert_dim8_beta4_T32
#print axioms cert_dim12_beta12_T1
#print axioms cert_dim12_beta6_T56
#print axioms cert_dim16_beta8_T81
#print axioms cert_dim20_beta8_T108
#print axioms cert_dim20_beta4_T195

/-! ## Section 4: Wave-3 Zero-Code-Edit Blichfeldt Flagships (`dim-4, dim-8, dim-12`) -/

/-- Wave-3 Blichfeldt: `dim-4`, `BKZ-4`, `T = 1`, `γ = 1249 / 1000` (`1.2490`). -/
theorem cert_blich_dim4_beta4_T1 :
    RiscvPrefixCertificate 4 (bkzImage cfg_dim4_beta4_T1) W_dim4_beta4_T1 S_dim4_beta4_T1 1249 1000 :=
  bkz_wave1A_certificate_blich cfg_dim4_beta4_T1 W_dim4_beta4_T1 S_dim4_beta4_T1 1249 1000
    (by unfold BkzConfig.valid; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    target_blich_dim4_beta4 target_dim4_beta4_T1.2

/-- Wave-3 Blichfeldt: `dim-8`, `BKZ-8`, `T = 1`, `γ = 363 / 250` (`1.4520`). -/
theorem cert_blich_dim8_beta8_T1 :
    RiscvPrefixCertificate 8 (bkzImage cfg_dim8_beta8_T1) W_dim8_beta8_T1 S_dim8_beta8_T1 363 250 :=
  bkz_wave1A_certificate_blich cfg_dim8_beta8_T1 W_dim8_beta8_T1 S_dim8_beta8_T1 363 250
    (by unfold BkzConfig.valid; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    target_blich_dim8_beta8 target_dim8_beta8_T1.2

/-- Wave-3 Blichfeldt: `dim-12`, `BKZ-12`, `T = 1`, `γ = 203 / 125` (`1.6240`). -/
theorem cert_blich_dim12_beta12_T1 :
    RiscvPrefixCertificate 12 (bkzImage cfg_dim12_beta12_T1) W_dim12_beta12_T1 S_dim12_beta12_T1 203 125 :=
  bkz_wave1A_certificate_blich cfg_dim12_beta12_T1 W_dim12_beta12_T1 S_dim12_beta12_T1 203 125
    (by unfold BkzConfig.valid; decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    target_blich_dim12_beta12 target_dim12_beta12_T1.2

#print axioms bkz_wave1A_certificate_blich
#print axioms cert_blich_dim4_beta4_T1
#print axioms cert_blich_dim8_beta8_T1
#print axioms cert_blich_dim12_beta12_T1

end HermiteSVP.Bkz.Certificate
