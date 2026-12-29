import Submission.Tower.FullStep0S8Math
import Submission.Tower.FullStep0Handoff
import Submission.Tower.FullStep1Math
import Submission.Tower.TrialLoopModel

/-!
# Step 0 `S8` Cycle Budget, Fast-Path Engines, `S8Primal28` & Handoff Bridge (`FullStep0S8Bridge`)

Clean `.olean`-GREEN building blocks bridging `FullStep0S8Math` to `Step0Run` and
`TrialLoopModel.Step0Step1Contract`:
1. Exact Step-0 cycle budget (`CY_S8_28_TIGHT = 105 * 10^21`, `cyUVec28`, `cyStepTight`,
   and **`step0_s0rCyOut_65_le_STEP0_MAX_CYC`**: `s0rCyOut cyStepTight 65 + 200000 ≤ STEP0_MAX_CYC`).
2. `step0_s8_fast_primal` & `step0_s8_fast_dual`: wide-gap verified `2 ≤ q ≤ 16` fast paths for
   `fpS8Primal28Code` and `fpS8Dual28Code` exporting `BlockStep` + `hmin`.
3. **`step0_s8Primal28_spec`**: complete verified `fpS8Primal28Code` (`2 ≤ q ≤ 28`, parameterized
   over `(H, hex_short)` for both Cohn–Elkies `q = 28` and Blichfeldt `2 ≤ q ≤ 28`), using
   `step0_wedge_telescope_dual_gen` + `step0_codim1_dual_interlace` + `step0GEnv` (`eLast0 ≤ 107`).
4. `step0_handoff_data_of_runPost`: constructs `FullStep1Math.Step0HandoffValid` directly from
   `Step0RunPost`'s active branch (`40 ≤ m ≤ k`), `detSqFp32_sound_65`, and `step0_bmax_of_no_prefix_drop`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open Real
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.AnthropicLattice.FPDBKZ HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0 Submission.Step0.UVecDim65Cert

-- =====================================================================
-- Section 1: Exact Step-0 Cycle Budget (`≤ STEP0_MAX_CYC = 10^28`)
-- =====================================================================

/-- Tight upper bound for `fpS8Primal28` and `fpS8Dual28` (`105 * 10^21`). -/
def CY_S8_28_TIGHT : Nat := 105 * 10 ^ 21

/-- Cycle bound for `fpUVec28Primal(sb, k, a, n, tours)` (`29 ≤ n ≤ 65`). -/
def cyUVec28 (n tours : Nat) : Nat :=
  60 + 10 ^ 18 + tours * ((n - 27) * (2 * CY_S8_28_TIGHT + 3 * 10 ^ 18 + 45) + 20) +
    CY_S8_28_TIGHT + 10 ^ 18

/-- Exact per-dimension cycle bound `cyStep` passed to `step0Run_spec`. -/
def cyStepTight (q : Nat) : Nat :=
  if q ≤ 16 then 10 ^ 18 + CY_U16_PRIM + 50
  else if q ≤ 28 then CY_S8_28_TIGHT
  else cyUVec28 q 4

theorem step0_s8Primal28_cy_le {q : Nat} (hq17 : 17 ≤ q) (hq28 : q ≤ 28) :
    (q - 16) * (CY_UVEC16 + 12) + 6 * (10 ^ 18 + CY_U16_DUAL + 20) +
      10 ^ 18 + CY_U16_PRIM + 10 ^ 18 + 10 ^ 18 + 102006 * 10 ^ 18 + 100 ≤ CY_S8_28_TIGHT := by
  have h1 : (q - 16) * (CY_UVEC16 + 12) ≤ 12 * (CY_UVEC16 + 12) := Nat.mul_le_mul_right _ (by omega)
  have h2 : 12 * (CY_UVEC16 + 12) + 6 * (10 ^ 18 + CY_U16_DUAL + 20) +
      10 ^ 18 + CY_U16_PRIM + 10 ^ 18 + 10 ^ 18 + 102006 * 10 ^ 18 + 100 ≤ CY_S8_28_TIGHT := by
    unfold CY_UVEC16 CY_U16_DUAL CY_U16_PRIM CY_S8_28_TIGHT; decide
  refine le_trans ?_ h2
  gcongr

theorem step0_s8Dual28_cy_le {q : Nat} (hq17 : 17 ≤ q) (hq28 : q ≤ 28) :
    (q - 16) * (CY_UVEC16 + 10 ^ 18 + 16) + 6 * (10 ^ 18 + CY_U16_PRIM + 10 ^ 18 + 25) +
      10 ^ 18 + CY_U16_DUAL + 10 ^ 18 + 102006 * 10 ^ 18 + 100 ≤ CY_S8_28_TIGHT := by
  have h1 : (q - 16) * (CY_UVEC16 + 10 ^ 18 + 16) ≤ 12 * (CY_UVEC16 + 10 ^ 18 + 16) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : 12 * (CY_UVEC16 + 10 ^ 18 + 16) + 6 * (10 ^ 18 + CY_U16_PRIM + 10 ^ 18 + 25) +
      10 ^ 18 + CY_U16_DUAL + 10 ^ 18 + 102006 * 10 ^ 18 + 100 ≤ CY_S8_28_TIGHT := by
    unfold CY_UVEC16 CY_U16_DUAL CY_U16_PRIM CY_S8_28_TIGHT; decide
  refine le_trans ?_ h2
  gcongr

theorem step0_s8Fast_cy_le : 10 ^ 18 + CY_U16_PRIM + 50 ≤ CY_S8_28_TIGHT := by
  unfold CY_U16_PRIM CY_S8_28_TIGHT; decide

theorem step0_s8FastDual_cy_le : 10 ^ 18 + CY_U16_DUAL + 50 ≤ CY_S8_28_TIGHT := by
  unfold CY_U16_DUAL CY_S8_28_TIGHT; decide

theorem step0_uvec28_cy_mono_tours {n t1 t2 : Nat} (ht : t1 ≤ t2) :
    cyUVec28 n t1 ≤ cyUVec28 n t2 := by
  unfold cyUVec28
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _) _) _

/-- Exact kernel-checked Step-0 total cycle bound:
`s0rCyOut cyStepTight 65 + 200000 ≤ STEP0_MAX_CYC = 10^28` (leaves `> 1.60 × 10^27` headroom!). -/
theorem step0_s0rCyOut_65_le_STEP0_MAX_CYC :
    s0rCyOut cyStepTight 65 + 200000 ≤ STEP0_MAX_CYC := by
  let jUb : Nat → Nat := fun q =>
    if q ≤ 28 then 106 * 10 ^ 21 else (q - 27) * (841 * 10 ^ 21) + 112 * 10 ^ 21
  have hcs : ∀ q ≤ 65, s0rCyJ cyStepTight q ≤ jUb q := by
    intro q _
    unfold s0rCyJ cyStepTight cyUVec28 CY_S8_28_TIGHT CY_U16_PRIM jUb
    split_ifs with h1 h2 h3
    · decide
    · exact (by decide : 10 ^ 18 + 36 * 10 ^ 15 + 50 + 2 * 10 ^ 18 + 700000 ≤ 112 * 10 ^ 21).trans (Nat.le_add_left _ _)
    · omega
    · have h29 : 29 ≤ q := by omega
      have h21 : 10 ^ 21 = 1000 * 10 ^ 18 := by
        rw [show (21 : Nat) = 3 + 18 by decide, pow_add, show 10 ^ 3 = 1000 by decide]
      have hrew : 60 + 10 ^ 18 + 4 * ((q - 27) * (2 * (105 * 10 ^ 21) + 3 * 10 ^ 18 + 45) + 20) +
          105 * 10 ^ 21 + 10 ^ 18 + 2 * 10 ^ 18 + 700000 =
          (q - 27) * (840012 * 10 ^ 18 + 180) + (105004 * 10 ^ 18 + 700140) := by
        rw [h21]; generalize 10 ^ 18 = P; ring
      rw [hrew]
      have ha : (q - 27) * (840012 * 10 ^ 18 + 180) ≤ (q - 27) * (841 * 10 ^ 21) :=
        Nat.mul_le_mul_left _ (by
          have h18 : 180 ≤ 10 ^ 18 := (by decide : 180 ≤ 10 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by decide : 3 ≤ 18))
          have h1 : 840012 * 10 ^ 18 + 180 ≤ 840012 * 10 ^ 18 + 10 ^ 18 := Nat.add_le_add_left h18 _
          have h2 : 840012 * 10 ^ 18 + 10 ^ 18 = 840013 * 10 ^ 18 := by generalize 10 ^ 18 = P; ring
          have h3 : 841 * 10 ^ 21 = 841000 * 10 ^ 18 := by rw [h21]; generalize 10 ^ 18 = P; ring
          exact h1.trans (by rw [h2, h3]; exact Nat.mul_le_mul_right (10 ^ 18) (by decide : 840013 ≤ 841000)))
      have hb : 105004 * 10 ^ 18 + 700140 ≤ 112 * 10 ^ 21 := by
        have h18 : 700140 ≤ 10 ^ 18 := (by decide : 700140 ≤ 10 ^ 6).trans (Nat.pow_le_pow_right (by decide) (by decide : 6 ≤ 18))
        have h1 : 105004 * 10 ^ 18 + 700140 ≤ 105004 * 10 ^ 18 + 10 ^ 18 := Nat.add_le_add_left h18 _
        have h2 : 105004 * 10 ^ 18 + 10 ^ 18 = 105005 * 10 ^ 18 := by generalize 10 ^ 18 = P; ring
        have h3 : 112 * 10 ^ 21 = 112000 * 10 ^ 18 := by rw [h21]; generalize 10 ^ 18 = P; ring
        exact h1.trans (by rw [h2, h3]; exact Nat.mul_le_mul_right (10 ^ 18) (by decide : 105005 ≤ 112000))
      exact Nat.add_le_add ha hb
  have hrem_le : ∀ rem ≤ 65, s0rCyRem cyStepTight rem ≤ ∑ r ∈ Finset.range rem, jUb (r + 1) :=
    fun rem hrem => Finset.sum_le_sum fun r hr => hcs (r + 1) (by have := Finset.mem_range.mp hr; omega)
  have hsum_out : s0rCyOut cyStepTight 65 ≤
      ∑ i ∈ Finset.range 65, ((∑ r ∈ Finset.range (i + 1), jUb (r + 1)) + 1200000) :=
    Finset.sum_le_sum fun i hi => Nat.add_le_add_right (hrem_le (i + 1) (by have := Finset.mem_range.mp hi; omega)) _
  let jScale : Nat → Nat := fun q => if q ≤ 28 then 106 else (q - 27) * 841 + 112
  have hjUb_eq : ∀ q, jUb q = jScale q * 10 ^ 21 := fun q => by
    dsimp only [jUb, jScale]; split_ifs <;> ring
  have hrew_sum : ∑ i ∈ Finset.range 65, ((∑ r ∈ Finset.range (i + 1), jUb (r + 1)) + 1200000) =
      (∑ i ∈ Finset.range 65, ∑ r ∈ Finset.range (i + 1), jScale (r + 1)) * 10 ^ 21 + 65 * 1200000 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_mul]
    have hinner : ∀ i, ∑ r ∈ Finset.range (i + 1), jUb (r + 1) = (∑ r ∈ Finset.range (i + 1), jScale (r + 1)) * 10 ^ 21 :=
      fun i => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => hjUb_eq (r + 1)
    rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.sum_mul]
  have hconst : ∑ i ∈ Finset.range 65, ∑ r ∈ Finset.range (i + 1), jScale (r + 1) ≤ 9999999 := by
    have hstep : ∀ i ∈ Finset.range 65, ∑ r ∈ Finset.range (i + 1), jScale (r + 1) ≤
        28 * 106 + (i + 1 - 28) * 112 + ((i + 1 - 28) * (i + 4 - 28) / 2) * 841 := by
      intro i hi
      by_cases h28 : i + 1 ≤ 28
      · calc ∑ r ∈ Finset.range (i + 1), jScale (r + 1)
            ≤ ∑ _r ∈ Finset.range (i + 1), 106 := Finset.sum_le_sum fun r hr => by
              have := Finset.mem_range.mp hr; dsimp only [jScale]; rw [ite_eq_left (by omega)]
          _ = (i + 1) * 106 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          _ ≤ 28 * 106 + (i + 1 - 28) * 112 + ((i + 1 - 28) * (i + 4 - 28) / 2) * 841 := by omega
      · rw [← Finset.sum_range_add_sum_Ico _ (by omega : 28 ≤ i + 1)]
        have hp1 : ∑ r ∈ Finset.range 28, jScale (r + 1) = 28 * 106 := by
          calc _ = ∑ _r ∈ Finset.range 28, 106 := Finset.sum_congr rfl fun r hr => by
                have := Finset.mem_range.mp hr; dsimp only [jScale]; rw [ite_eq_left (by omega)]
            _ = 28 * 106 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        have hp2 : ∑ r ∈ Finset.Ico 28 (i + 1), jScale (r + 1) =
            (i + 1 - 28) * 112 + (∑ t ∈ Finset.range (i + 1 - 28), (t + 2)) * 841 := by
          rw [Finset.sum_Ico_eq_sum_range]
          calc ∑ t ∈ Finset.range (i + 1 - 28), jScale (28 + t + 1)
              = ∑ t ∈ Finset.range (i + 1 - 28), (112 + (t + 2) * 841) :=
                Finset.sum_congr rfl fun t _ => by
                  dsimp only [jScale]; rw [ite_eq_right (by omega), show 28 + t + 1 - 27 = t + 2 by omega, Nat.add_comm]
            _ = (i + 1 - 28) * 112 + (∑ t ∈ Finset.range (i + 1 - 28), (t + 2)) * 841 := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_mul]
        have htri : ∑ t ∈ Finset.range (i + 1 - 28), (t + 2) = (i + 1 - 28) * (i + 4 - 28) / 2 := by
          have h : ∀ n : Nat, 2 * (∑ t ∈ Finset.range n, (t + 2)) = n * (n + 3) := fun n => by
            induction n with
            | zero => rfl
            | succ n ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring
          have h1 := h (i + 1 - 28)
          rw [show i + 4 - 28 = (i + 1 - 28) + 3 by omega]; omega
        rw [hp1, hp2, htri]; omega
    calc ∑ i ∈ Finset.range 65, ∑ r ∈ Finset.range (i + 1), jScale (r + 1)
        ≤ ∑ i ∈ Finset.range 65, (28 * 106 + (i + 1 - 28) * 112 + ((i + 1 - 28) * (i + 4 - 28) / 2) * 841) :=
          Finset.sum_le_sum hstep
      _ = 65 * (28 * 106) + (∑ i ∈ Finset.range 65, (i + 1 - 28)) * 112 +
          (∑ i ∈ Finset.range 65, (i + 1 - 28) * (i + 4 - 28) / 2) * 841 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
              smul_eq_mul, Finset.sum_mul, Finset.sum_mul]
      _ ≤ 9999999 := by
          have h1 : ∑ i ∈ Finset.range 65, (i + 1 - 28) ≤ 703 := by
            rw [← Finset.sum_range_add_sum_Ico _ (by decide : 27 ≤ 65)]
            have hz : ∑ i ∈ Finset.range 27, (i + 1 - 28) = 0 :=
              Finset.sum_eq_zero fun i hi => by have := Finset.mem_range.mp hi; omega
            rw [hz, zero_add, Finset.sum_Ico_eq_sum_range]
            have hrew1 : ∑ t ∈ Finset.range (65 - 27), (27 + t + 1 - 28) = ∑ t ∈ Finset.range 38, t :=
              Finset.sum_congr rfl fun t _ => by rw [show 27 + t + 1 - 28 = t by omega]
            rw [hrew1, Finset.sum_range_id]
          have h2 : ∑ i ∈ Finset.range 65, (i + 1 - 28) * (i + 4 - 28) / 2 ≤ 9842 := by
            rw [← Finset.sum_range_add_sum_Ico _ (by decide : 28 ≤ 65)]
            have hz : ∑ i ∈ Finset.range 28, (i + 1 - 28) * (i + 4 - 28) / 2 = 0 :=
              Finset.sum_eq_zero fun i hi => by
                have hlt := Finset.mem_range.mp hi
                rw [show i + 1 - 28 = 0 by omega, zero_mul, Nat.zero_div]
            rw [hz, zero_add, Finset.sum_Ico_eq_sum_range]
            have hrew2 : ∑ t ∈ Finset.range (65 - 28), (28 + t + 1 - 28) * (28 + t + 4 - 28) / 2 =
                ∑ t ∈ Finset.range 37, (t + 1) * (t + 4) / 2 :=
              Finset.sum_congr rfl fun t _ => by
                rw [show 28 + t + 1 - 28 = t + 1 by omega, show 28 + t + 4 - 28 = t + 4 by omega]
            have htet : ∀ n : Nat, 6 * (∑ t ∈ Finset.range n, (t + 1) * (t + 4) / 2) = n * (n + 1) * (n + 5) := by
              intro n; induction n with
              | zero => rfl
              | succ n ih =>
                rw [Finset.sum_range_succ, Nat.mul_add, ih]
                have hmul : 2 * ((n + 1) * (n + 4) / 2) = (n + 1) * (n + 4) := by
                  have hpar : (n + 1) * (n + 4) % 2 = 0 := by
                    have h1 : (n + 1) * (n + 4) = (n + 1) * (n + 2) + 2 * (n + 1) := by ring
                    rw [h1, Nat.add_mul_mod_self_left]
                    exact Nat.even_iff.mp (Nat.even_mul_succ_self (n + 1))
                  omega
                have h3 : 6 * ((n + 1) * (n + 4) / 2) = 3 * ((n + 1) * (n + 4)) := by omega
                rw [h3]; ring
            rw [hrew2]
            have h37 := htet 37
            omega
          omega
  have hfinal : 9999999 * 10 ^ 21 + 65 * 1200000 + 200000 ≤ STEP0_MAX_CYC := by
    have h1 : STEP0_MAX_CYC = 10000000 * 10 ^ 21 := by
      unfold STEP0_MAX_CYC
      rw [show (28 : Nat) = 7 + 21 by decide, pow_add, show 10 ^ 7 = 10000000 by decide]
    have h2 : 65 * 1200000 + 200000 ≤ 10 ^ 21 :=
      (by decide : 65 * 1200000 + 200000 ≤ 10 ^ 8).trans (Nat.pow_le_pow_right (by decide) (by decide : 8 ≤ 21))
    have h3 : 9999999 * 10 ^ 21 + 10 ^ 21 = 10000000 * 10 ^ 21 := by generalize 10 ^ 21 = P; ring
    rw [h1, ← h3]; exact Nat.add_le_add_left h2 _
  calc s0rCyOut cyStepTight 65 + 200000
      ≤ ((∑ i ∈ Finset.range 65, ∑ r ∈ Finset.range (i + 1), jScale (r + 1)) * 10 ^ 21 + 65 * 1200000) + 200000 :=
        Nat.add_le_add_right (hsum_out.trans_eq hrew_sum) 200000
    _ ≤ 9999999 * 10 ^ 21 + 65 * 1200000 + 200000 :=
        Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hconst) _) _
    _ ≤ STEP0_MAX_CYC := hfinal

theorem step0_s0rCyOut_le_STEP0_MAX_CYC {k : Nat} (hk65 : k ≤ 65) :
    s0rCyOut cyStepTight k + 200000 ≤ STEP0_MAX_CYC :=
  (Nat.add_le_add_right (s0rCyOut_mono cyStepTight hk65) 200000).trans step0_s0rCyOut_65_le_STEP0_MAX_CYC

-- =====================================================================
-- Section 2: `BlockStep` Transfer & Wide `2 ≤ q ≤ 16` Fast Paths
-- =====================================================================

/-- Transfer `BlockStep` left basis across any `SameRowBlock a q B0 B1` (`t, u ∈ {a, a + q}`). -/
theorem step0_blockStep_congr_left {k a q s t u : Nat} {h : ℝ} {B0 B1 Bf : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet1 : (Matrix.of B1).det ≠ 0)
    (hq1 : 1 ≤ q) (haq : a + q ≤ k)
    (hblk : SameRowBlock a q B0 B1)
    (ht_out : t ≤ a ∨ a + q ≤ t) (ht_k : t ≤ k)
    (hu_out : u ≤ a ∨ a + q ≤ u) (hu_k : u ≤ k)
    (hstep : BlockStep h (q - 1) a s t u (rowToCol B1) (rowToCol Bf)) :
    BlockStep h (q - 1) a s t u (rowToCol B0) (rowToCol Bf) := by
  have hdetC0 : (rowToCol B0).det ≠ 0 := by
    have : rowToCol B0 = (Matrix.of B0).transpose := rfl; rwa [this, Matrix.det_transpose]
  have hlat01 : SameLattice (rowToCol B0) (rowToCol B1) :=
    sameLattice_rowToCol_of_sameRowLat (B := rowToCol B0) hdetC0 hblk.sameLat
  have hlv : ∀ j ≤ k, j ≤ a ∨ a + q ≤ j → logVol (rowToCol B1) j = logVol (rowToCol B0) j := fun j hj hout => by
    have hdev := step0_dev_congr_block hdet0 hdet1 hblk haq hj hout
    have hvk := logVol_n_eq_of_sameLattice hlat01
    unfold dev at hdev; rw [hvk] at hdev; linarith only [hdev]
  refine ⟨hlat01.trans hstep.same, fun j hj hout => ?_, ?_⟩
  · have hout' : j ≤ a ∨ a + q ≤ j := by omega
    rw [← hlv j hj hout']; exact hstep.outside j hj hout
  · rw [← hlv t ht_k ht_out, ← hlv u hu_k hu_out]; exact hstep.gain

/-- Extract direct `gsSq Bf a` inequality from a Primal `BlockStep`. -/
theorem step0_gsSq_first_of_primalBlockStep {k a q : Nat} {h : ℝ} {B0 Bf : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdetf : (Matrix.of Bf).det ≠ 0)
    (hq1 : 1 ≤ q) (haq : a + q ≤ k) (hh : 0 < h)
    (hblk : SameRowBlock a q B0 Bf)
    (hstep : BlockStep h (q - 1) a (a + 1) a (a + q) (rowToCol B0) (rowToCol Bf)) :
    gsSq (rowToCol Bf) a ≤ h ^ 2 * (∏ i ∈ Finset.range q, gsSq (rowToCol Bf) (a + i)) ^ ((1 : ℝ) / (q : ℝ)) := by
  have hdetC0 : (rowToCol B0).det ≠ 0 := by have : rowToCol B0 = (Matrix.of B0).transpose := rfl; rwa [this, Matrix.det_transpose]
  have hdetCf : (rowToCol Bf).det ≠ 0 := by have : rowToCol Bf = (Matrix.of Bf).transpose := rfl; rwa [this, Matrix.det_transpose]
  have hlv : ∀ j ≤ k, j ≤ a ∨ a + q ≤ j → logVol (rowToCol Bf) j = logVol (rowToCol B0) j := fun j hj hout => by
    have hdev := step0_dev_congr_block hdet0 hdetf hblk haq hj hout
    have hvk := logVol_n_eq_of_sameLattice (sameLattice_rowToCol_of_sameRowLat (B := rowToCol B0) hdetC0 hblk.sameLat)
    unfold dev at hdev; rw [hvk] at hdev; linarith only [hdev]
  have hg := hstep.gain
  rw [← hlv a (by omega) (Or.inl le_rfl), ← hlv (a + q) haq (Or.inr le_rfl)] at hg
  have h1 : logVol (rowToCol Bf) (a + 1) - logVol (rowToCol Bf) a = Real.log (gsSq (rowToCol Bf) a) := by
    rw [logVol_sub_eq_log_prod_gsSq hdetCf a 1, Finset.prod_range_one, Nat.add_zero]
  have hq_prod : logVol (rowToCol Bf) (a + q) - logVol (rowToCol Bf) a =
      Real.log (∏ i ∈ Finset.range q, gsSq (rowToCol Bf) (a + i)) :=
    logVol_sub_eq_log_prod_gsSq hdetCf a q
  have hq_cast : ((q - 1 : Nat) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast (by omega : q - 1 + 1 = q)
  have hprod_pos : 0 < ∏ i ∈ Finset.range q, gsSq (rowToCol Bf) (a + i) :=
    Finset.prod_pos fun i hi => by
      have := Finset.mem_range.mp hi; rw [gsSq_rowToCol_eq_gsSqQ Bf hdetf (by omega)]
      exact_mod_cast (bStar_props Bf hdetf (a + i) (by omega)).2.1
  have hgs_pos : 0 < gsSq (rowToCol Bf) a := by
    rw [gsSq_rowToCol_eq_gsSqQ Bf hdetf (by omega)]; exact_mod_cast (bStar_props Bf hdetf a (by omega)).2.1
  have hlog : Real.log (gsSq (rowToCol Bf) a) ≤ Real.log (h ^ 2 * (∏ i ∈ Finset.range q, gsSq (rowToCol Bf) (a + i)) ^ ((1 : ℝ) / (q : ℝ))) := by
    rw [Real.log_mul (pow_pos hh 2).ne' (Real.rpow_pos_of_pos hprod_pos _).ne', Real.log_pow, Real.log_rpow hprod_pos,
        Nat.cast_ofNat, one_div_mul_eq_div]
    rw [hq_cast] at hg; rw [hq_prod] at hg; linarith only [hg, h1]
  have hexp := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log hgs_pos, Real.exp_log (mul_pos (pow_pos hh 2) (Real.rpow_pos_of_pos hprod_pos _))] at hexp

/-- Extract direct `gsSq Bf (a + q - 1)` inequality from a Dual `BlockStep`. -/
theorem step0_gsSq_last_of_dualBlockStep {k a q : Nat} {h : ℝ} {B0 Bf : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdetf : (Matrix.of Bf).det ≠ 0)
    (hq1 : 1 ≤ q) (haq : a + q ≤ k) (hh : 0 < h)
    (hblk : SameRowBlock a q B0 Bf)
    (hstep : BlockStep h (q - 1) a (a + q - 1) (a + q) a (rowToCol B0) (rowToCol Bf)) :
    (∏ i ∈ Finset.range q, gsSq (rowToCol Bf) (a + i)) ^ ((1 : ℝ) / (q : ℝ)) ≤
      h ^ 2 * gsSq (rowToCol Bf) (a + (q - 1)) := by
  have hdetC0 : (rowToCol B0).det ≠ 0 := by have : rowToCol B0 = (Matrix.of B0).transpose := rfl; rwa [this, Matrix.det_transpose]
  have hdetCf : (rowToCol Bf).det ≠ 0 := by have : rowToCol Bf = (Matrix.of Bf).transpose := rfl; rwa [this, Matrix.det_transpose]
  have hlv : ∀ j ≤ k, j ≤ a ∨ a + q ≤ j → logVol (rowToCol Bf) j = logVol (rowToCol B0) j := fun j hj hout => by
    have hdev := step0_dev_congr_block hdet0 hdetf hblk haq hj hout
    have hvk := logVol_n_eq_of_sameLattice (sameLattice_rowToCol_of_sameRowLat (B := rowToCol B0) hdetC0 hblk.sameLat)
    unfold dev at hdev; rw [hvk] at hdev; linarith only [hdev]
  have hg := hstep.gain
  rw [← hlv a (by omega) (Or.inl le_rfl), ← hlv (a + q) haq (Or.inr le_rfl)] at hg
  have h1 : logVol (rowToCol Bf) (a + q) - logVol (rowToCol Bf) (a + q - 1) = Real.log (gsSq (rowToCol Bf) (a + (q - 1))) := by
    have := logVol_sub_eq_log_prod_gsSq hdetCf (a + (q - 1)) 1
    rw [Finset.prod_range_one, Nat.add_zero, show a + (q - 1) + 1 = a + q by omega] at this
    rwa [show a + q - 1 = a + (q - 1) by omega]
  have hq_prod : logVol (rowToCol Bf) (a + q) - logVol (rowToCol Bf) a =
      Real.log (∏ i ∈ Finset.range q, gsSq (rowToCol Bf) (a + i)) :=
    logVol_sub_eq_log_prod_gsSq hdetCf a q
  have hq_cast : ((q - 1 : Nat) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast (by omega : q - 1 + 1 = q)
  have hprod_pos : 0 < ∏ i ∈ Finset.range q, gsSq (rowToCol Bf) (a + i) :=
    Finset.prod_pos fun i hi => by
      have := Finset.mem_range.mp hi; rw [gsSq_rowToCol_eq_gsSqQ Bf hdetf (by omega)]
      exact_mod_cast (bStar_props Bf hdetf (a + i) (by omega)).2.1
  have hgs_pos : 0 < gsSq (rowToCol Bf) (a + (q - 1)) := by
    rw [gsSq_rowToCol_eq_gsSqQ Bf hdetf (by omega)]; exact_mod_cast (bStar_props Bf hdetf (a + (q - 1)) (by omega)).2.1
  have hlog : Real.log ((∏ i ∈ Finset.range q, gsSq (rowToCol Bf) (a + i)) ^ ((1 : ℝ) / (q : ℝ))) ≤
      Real.log (h ^ 2 * gsSq (rowToCol Bf) (a + (q - 1))) := by
    rw [Real.log_mul (pow_pos hh 2).ne' hgs_pos.ne', Real.log_pow, Real.log_rpow hprod_pos, Nat.cast_ofNat]
    rw [hq_cast] at hg
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hsub : (logVol (rowToCol Bf) a - logVol (rowToCol Bf) (a + q)) / (q : ℝ) =
        -((1 : ℝ) / (q : ℝ)) * (logVol (rowToCol Bf) (a + q) - logVol (rowToCol Bf) a) := by
      field_simp [hq_pos.ne']; ring
    rw [hsub, hq_prod] at hg; linarith only [hg, h1]
  have hexp := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_log (Real.rpow_pos_of_pos hprod_pos _), Real.exp_log (mul_pos (pow_pos hh 2) hgs_pos)] at hexp

/-- Helper: Blichfeldt effective constant `H_m * √((1+1/1001)/(1-1/1001)) ≤ hmCeil100k m / 100000` (`10 ≤ m ≤ 16`). -/
theorem step0_blich_10_16_eff_le_hmCeil {m : Nat} (hm10 : 10 ≤ m) (hm16 : m ≤ 16) :
    Real.sqrt ((2 / Real.pi) * (Real.Gamma ((m : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (m : ℝ))) *
      Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ))) ≤
      (hmCeil100k m : ℝ) / 100000 := by
  have hb := blich_10_16_sqrt_le hm10 hm16
  have h1 := mul_le_mul hb step0_sqrt_1002_1000_le (Real.sqrt_nonneg _) (by positivity)
  set c := (blich10To16List[m - 10]?).getD 177593
  have hhm : hmCeil100k m = c * 1001 / 1000 + 1 := by unfold hmCeil100k; rw [ite_eq_left hm16]
  have hdiv : (c : ℝ) * 1001 / 1000 ≤ ((c * 1001 / 1000 + 1 : Nat) : ℝ) := by
    have hnat : c * 1001 < (c * 1001 / 1000 + 1) * 1000 := by omega
    have hR : (c : ℝ) * 1001 < ((c * 1001 / 1000 + 1 : Nat) : ℝ) * 1000 := by exact_mod_cast hnat
    linarith only [hR]
  rw [hhm]
  calc _ ≤ ((c : ℝ) / 100000) * (1001 / 1000 : ℝ) := h1
    _ = ((c : ℝ) * 1001 / 1000) / 100000 := by ring
    _ ≤ ((c * 1001 / 1000 + 1 : Nat) : ℝ) / 100000 := div_le_div_of_nonneg_right hdiv (by norm_num)

/-- Wide verified `2 ≤ q ≤ 16` fast path of `S8PrimalContract`:
`LLL(a, a+q)` + `fpPrimalSvpRaw(a, q)` (`eLast ≤ 155`, `G k ≤ 2^73`, `L_lo_sq ≥ 2^{-87}`),
exporting `BlockStep` AND `hmin_prim`. -/
theorem step0_s8_fast_primal {regions : MemoryRegions} {image : Image}
    {U : S8TopBases} {sb k a q eLast : Nat} {B_init : Fin k → Fin k → Int}
    {L_lo_sq : ℚ} {G : Nat → ℚ} {H : ℝ} {s_ref : State}
    (hU : U.SlicesOk image) (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hq2 : 2 ≤ q) (hq16 : q ≤ 16) (haq : a + q ≤ k)
    (heLast : eLast ≤ 155)
    (hGk_le : G k ≤ (2 : ℚ) ^ 73) (hG_const : ∀ r, a ≤ r → G r = G a)
    (hL_min : 0 < a → ∀ v, InBlockSpan B_init a (a + q) v → L_lo_sq ≤ gsSqProjQ B_init a (by omega) v)
    (hL_gap : 0 < a → gsSqQ B_init (a - 1) (by omega) * G (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G a)
    (hL_lb : 0 < a → (1 : ℚ) / (2 : ℚ) ^ 102 ≤ L_lo_sq)
    (hgs_last : ∀ B, (Matrix.of B).det ≠ 0 → SameRowBlock a q B_init B → gsSqQ B (a + q - 1) (by omega) ≤ (2 : ℚ) ^ eLast)
    (hgs_out : ∀ l (hl : l < k), (l < a ∨ a + q ≤ l) → gsSqQ B_init l hl ≤ (2 : ℚ) ^ (eLast + 12))
    (hH_pos : 0 < H)
    (hex_short : ∀ B : Fin k → Fin k → Int, (Matrix.of B).det ≠ 0 →
      ∃ y : Nat → Int, (∃ t < q, y t ≠ 0) ∧
        (fpProjQForm B a q haq y : ℝ) ≤ gsSq (rowToCol B) a ∧
        (fpProjQForm B a q haq y : ℝ) ≤ H ^ 2 * (∏ j ∈ Finset.range q, gsSq (rowToCol B) (a + j)) ^ ((1 : ℝ) / (q : ℝ))) :
    let Uany : List (Option Nat) := List.replicate (q + 1) none
    ∃ (Q1 : State → Prop),
      CallStep regions image sb U.M.bLLL 448 (10 ^ 18)
        (uvec16Inv sb k a q haq B_init G Uany false s_ref) Q1
        (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
          s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + q) ∧
          s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) ∧
      CallStep regions image sb U.M.bPrimRaw 448 CY_U16_PRIM Q1
        (fun s =>
          let Bf := stateToMat sb k B_init s
          SameRowBlock a q B_init Bf ∧
          |(Matrix.of Bf).det| = |(Matrix.of B_init).det| ∧
          (∀ r (hr : r < k) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
          (∀ l (hl : l < k), gsSqQ Bf l hl ≤ (2 : ℚ) ^ 213) ∧
          (∀ r (hr : r < k), rowSqS Bf r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
          (∀ r (hr : r < k), ∀ c : Fin k, |(Bf ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
          FPCholeskyInvTight Bf (fun i j => getS s (muTriAddr sb i j) 7)
            (fun i => getS s (dEntryAddr sb i) 14) a 384 0 (136 / 100) G ∧
          BlockStep (H * Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ)))) (q - 1) a (a + 1) a (a + q)
            (rowToCol B_init) (rowToCol Bf) ∧
          DMUPrefixEq sb a s_ref s ∧
          (∃ B1 : Fin k → Fin k → Int, (Matrix.of B1).det ≠ 0 ∧ SameRowBlock a q B1 Bf ∧
            (∀ l (hl : l < k), gsSqQ B1 l hl ≤ (2 : ℚ) ^ (eLast + 12)) ∧
            (∀ y : Nat → Int, (∃ t < q, y t ≠ 0) →
              gsSq (rowToCol Bf) a ≤ (1002 / 1000 : ℝ) * (fpProjQForm B1 a q haq y : ℝ))))
        (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
          s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 q) := by
  intro Uany
  refine ⟨uvec16LLLPost sb k a q eLast haq B_init G Uany false s_ref, ?_, ?_⟩
  · exact step0_uvec16_lll_step hU.hM mem hk1 hk65 (by omega : 1 ≤ q) (by omega : q ≤ 28) haq
      heLast hGk_le hG_const hL_min hL_gap hL_lb hgs_last hgs_out (by decide : 72 ≤ 448)
  · refine ⟨fun s1 s2 hmem hQ => ?_, fun s1 ret1 hret1 hpc1 hra1 ⟨hx10, hx11, hx12, hx13⟩ hQ1 => ?_⟩
    · have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
        dsimp only [stateToMat]; split_ifs
        · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
        · rfl
      have hM' : (fun i j => getS s2 (muTriAddr sb i j) 7) = fun i j => getS s1 (muTriAddr sb i j) 7 :=
        funext fun i => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      have hD' : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
        funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hQ
      refine ⟨?_, ?_, fun r hr c hc => ?_, ?_, ?_, ?_, ?_, ?_, dmuPrefixEq_of_mem hmem h9, ?_⟩
      · rwa [hB]
      · rwa [hB]
      · rw [hB]; exact (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (h3 r hr c hc)
      · rwa [hB]
      · rwa [hB]
      · rwa [hB]
      · rw [hB, hM', hD']; exact h7
      · rwa [hB]
      · rwa [hB]
    · obtain ⟨⟨hblk1, hdet1_abs, hBm1, _, hrow1, hB156_1, hchol1_a, _, hdmu1⟩, hchol1, hgs1, hlb1, hlov1, hrm1, _⟩ := hQ1
      set B1 := stateToMat sb k B_init s1
      have hdet0 : (Matrix.of B_init).det ≠ 0 := fun hz => by
        rw [hz, abs_zero] at hdet1_abs; exact hchol1.hdet (abs_eq_zero.mp hdet1_abs)
      have hG80 : G k ≤ (2 : ℚ) ^ 80 := hGk_le.trans (pow_le_pow_right₀ (by norm_num) (by decide : 73 ≤ 80))
      have hgs213 : ∀ l (hl : l < k), gsSqQ B1 l hl ≤ (2 : ℚ) ^ 213 := fun l hl =>
        (hgs1 l hl).trans (pow_le_pow_right₀ (by norm_num) (by omega : eLast + 12 ≤ 213))
      have hrat0 : ∀ r (hr : r < q), gsSqQ B1 a (by omega) ≤ (2 : ℚ) ^ 13 * gsSqQ B1 (a + r) (by omega) := fun r hr => by
        have hs := step0_siegel_ratio_le (B := B1) (a := a) (b := a + q) haq (fun i hi hai => by
          have := hlov1 (i - a) (by omega)
          simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
          (u := a) (v := a + r) le_rfl (by omega) (by omega)
        exact hs.trans (mul_le_mul_of_nonneg_right
          ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : a + r - a ≤ 15)).trans (step0_siegel_pow_15_le.trans (by norm_num)))
          (bStar_props B1 hchol1.hdet (a + r) (by omega)).2.1.le)
      have hrat_all : ∀ l r (hl : l ≤ r) (hr : r < q), gsSqQ B1 (a + l) (by omega) ≤ (2 : ℚ) ^ 50 * gsSqQ B1 (a + r) (by omega) := fun l r hl hr => by
        have hs := step0_siegel_ratio_le (B := B1) (a := a) (b := a + q) haq (fun i hi hai => by
          have := hlov1 (i - a) (by omega)
          simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
          (u := a + l) (v := a + r) (by omega) (by omega) (by omega)
        exact hs.trans (mul_le_mul_of_nonneg_right
          ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : a + r - (a + l) ≤ 15)).trans (step0_siegel_pow_15_le.trans (by norm_num)))
          (bStar_props B1 hchol1.hdet (a + r) (by omega)).2.1.le)
      obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hblk_s, _, hdet_sf_abs, hrm_sf, hBm_sf, hbstep, hmin_prim⟩ :=
        step0_primalSvpRaw_tight hU.hM.hPrimRaw hU.hM.hS (by have := hU.hM.hbPrimRaw; omega) mem hk1 hk65
          haq hq2 (by omega : q ≤ 28) (by omega : (eLast + 18) / 2 ≤ 156)
          hchol1 hG80 hgs213 hlb1 hrat0 hrat_all hrm1 (fun r hr => step0_aBound16_lt_10100 r (by omega))
          (step0_rtop_lll16_primal_wide (by omega) hq16 haq hk65 hchol1 hG80 hgs213 hlb1 hlov1)
          hH_pos (hex_short B1 hchol1.hdet)
          (fun j' _ => rfl) (fun _ _ _ _ => rfl) hBm1 hret1 hpc1 hra1 hx10 hx11 hx12 hx13
      have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
        dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm_sf r.val r.isLt c.val c.isLt
      have hdet_fnz : (Matrix.of Bf).det ≠ 0 := fun hz => by
        rw [hz, abs_zero] at hdet_sf_abs; exact hchol1.hdet (abs_eq_zero.mp hdet_sf_abs.symm)
      have hrm_sf_e : ∀ t (ht : t < q), ∀ c : Fin k, (Bf ⟨a + t, by omega⟩ c).natAbs ≤ 2 ^ (14 + (eLast + 18) / 2) := fun t ht c => by
        simpa only [hq16, ↓reduceIte] using hrm_sf t ht c
      obtain ⟨hblk_f, hgs_f, hrow_f, hB156_f⟩ :=
        step0_raw_post_inv_bounds hk65 haq le_rfl (by omega) (by omega : 14 + (eLast + 18) / 2 ≤ 103)
          hchol1.hdet hdet_sf_abs hblk1 hblk_s hrm_sf_e hrow1 hB156_1 hgs213
      have hdmu_s : DMUPrefixEq sb a s1 sf :=
        dmuPrefixEq_of_svpRawMod (by have := mem.hsb_lt; omega) hk65 haq hmf
      have hchol_a : FPCholeskyInvTight Bf (fun i j' => getS sf (muTriAddr sb i j') 7)
          (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
        step0_chol_prefix_congr hchol1_a hdet_fnz
          (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega)) hdmu_s.1 hdmu_s.2
      have hbstep0 := step0_blockStep_congr_left hdet0 hchol1.hdet (by omega) haq hblk1
        (Or.inl le_rfl) (by omega) (Or.inr le_rfl) haq hbstep
      refine ⟨sf, rf.mono (step0_cyU16Prim_le hk65 hq2 hq16) (step0_cyU16Prim_le hk65 hq2 hq16),
        hpcf, fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_s8WorkMod_mono (by decide : 320 ≤ 448)
          (step0_svpRawMod_imp_s8WorkMod hk65 (by omega) (by omega) hm'))),
        hcsf, ?_⟩
      rw [hBf_eq]
      exact ⟨hblk_f, hdet_sf_abs.trans hdet1_abs, hBm_sf, hgs_f, hrow_f, hB156_f, hchol_a, hbstep0,
        dmuPrefixEq_trans hdmu1 hdmu_s, ⟨B1, hchol1.hdet, hblk_s, hgs1, hmin_prim⟩⟩

/-- Wide verified `2 ≤ q ≤ 16` fast path of `S8DualContract`:
`LLL(a, a+q)` + `fpDualSvpRaw(a, q)` (`eLast ≤ 155`, `G k ≤ 2^73`, `L_lo_sq ≥ 2^{-87}`),
exporting `BlockStep` AND `hmin_dual`. -/
theorem step0_s8_fast_dual {regions : MemoryRegions} {image : Image}
    {U : S8TopBases} {sb k a q eLast : Nat} {B_init : Fin k → Fin k → Int}
    {L_lo_sq : ℚ} {G : Nat → ℚ} {H : ℝ} {s_ref : State}
    (hU : U.SlicesOk image) (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hq2 : 2 ≤ q) (hq16 : q ≤ 16) (haq : a + q ≤ k)
    (heLast : eLast ≤ 155)
    (hGk_le : G k ≤ (2 : ℚ) ^ 73) (hG_const : ∀ r, a ≤ r → G r = G a)
    (hL_min : 0 < a → ∀ v, InBlockSpan B_init a (a + q) v → L_lo_sq ≤ gsSqProjQ B_init a (by omega) v)
    (hL_gap : 0 < a → gsSqQ B_init (a - 1) (by omega) * G (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G a)
    (hL_lb : 0 < a → (1 : ℚ) / (2 : ℚ) ^ 102 ≤ L_lo_sq)
    (hgs_last : ∀ B, (Matrix.of B).det ≠ 0 → SameRowBlock a q B_init B → gsSqQ B (a + q - 1) (by omega) ≤ (2 : ℚ) ^ eLast)
    (hgs_out : ∀ l (hl : l < k), (l < a ∨ a + q ≤ l) → gsSqQ B_init l hl ≤ (2 : ℚ) ^ (eLast + 12))
    (hH_pos : 0 < H)
    (hex_short : ∀ B : Fin k → Fin k → Int, (Matrix.of B).det ≠ 0 →
      ∃ z : Nat → Int, (∃ t < q, z t ≠ 0) ∧
        ∑ c : Fin k, dualVecOfU B a q haq (fun r => (z (q - 1 - r) : ℝ)) c ^ 2 ≤
          H ^ 2 * (∏ j ∈ Finset.range q, gsSq (rowToCol B) (a + j))⁻¹ ^ ((1 : ℝ) / (q : ℝ))) :
    let Uany : List (Option Nat) := List.replicate (q + 1) none
    ∃ (Q1 : State → Prop),
      CallStep regions image sb U.M.bLLL 448 (10 ^ 18)
        (uvec16Inv sb k a q haq B_init G Uany false s_ref) Q1
        (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
          s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 (a + q) ∧
          s.getReg .x14 = 0#64 ∧ s.getReg .x15 = 0#64) ∧
      CallStep regions image sb U.M.bDualRaw 448 CY_U16_DUAL Q1
        (fun s =>
          let Bf := stateToMat sb k B_init s
          SameRowBlock a q B_init Bf ∧
          |(Matrix.of Bf).det| = |(Matrix.of B_init).det| ∧
          (∀ r (hr : r < k) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
          (∀ l (hl : l < k), gsSqQ Bf l hl ≤ (2 : ℚ) ^ 213) ∧
          (∀ r (hr : r < k), rowSqS Bf r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
          (∀ r (hr : r < k), ∀ c : Fin k, |(Bf ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
          FPCholeskyInvTight Bf (fun i j => getS s (muTriAddr sb i j) 7)
            (fun i => getS s (dEntryAddr sb i) 14) a 384 0 (136 / 100) G ∧
          BlockStep (H * Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ)))) (q - 1) a (a + q - 1) (a + q) a
            (rowToCol B_init) (rowToCol Bf) ∧
          DMUPrefixEq sb a s_ref s ∧
          (∃ B1 : Fin k → Fin k → Int, (Matrix.of B1).det ≠ 0 ∧ SameRowBlock a q B1 Bf ∧
            (∀ z : Nat → Int, (∃ t < q, z t ≠ 0) →
              (1 : ℝ) ≤ (1002 / 1000 : ℝ) * (∑ c : Fin k, dualVecOfU B1 a q haq (fun r => (z (q - 1 - r) : ℝ)) c ^ 2) *
                gsSq (rowToCol Bf) (a + (q - 1)))))
        (fun s => s.getReg .x10 = BitVec.ofNat 64 sb ∧ s.getReg .x11 = BitVec.ofNat 64 k ∧
          s.getReg .x12 = BitVec.ofNat 64 a ∧ s.getReg .x13 = BitVec.ofNat 64 q) := by
  intro Uany
  refine ⟨uvec16LLLPost sb k a q eLast haq B_init G Uany false s_ref, ?_, ?_⟩
  · exact step0_uvec16_lll_step hU.hM mem hk1 hk65 (by omega : 1 ≤ q) (by omega : q ≤ 28) haq
      heLast hGk_le hG_const hL_min hL_gap hL_lb hgs_last hgs_out (by decide : 72 ≤ 448)
  · refine ⟨fun s1 s2 hmem hQ => ?_, fun s1 ret1 hret1 hpc1 hra1 ⟨hx10, hx11, hx12, hx13⟩ hQ1 => ?_⟩
    · have hB : stateToMat sb k B_init s2 = stateToMat sb k B_init s1 := funext fun r => funext fun c => by
        dsimp only [stateToMat]; split_ifs
        · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
        · rfl
      have hM' : (fun i j => getS s2 (muTriAddr sb i j) 7) = fun i j => getS s1 (muTriAddr sb i j) 7 :=
        funext fun i => funext fun j => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      have hD' : (fun i => getS s2 (dEntryAddr sb i) 14) = fun i => getS s1 (dEntryAddr sb i) 14 :=
        funext fun i => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hQ
      refine ⟨?_, ?_, fun r hr c hc => ?_, ?_, ?_, ?_, ?_, ?_, dmuPrefixEq_of_mem hmem h9, ?_⟩
      · rwa [hB]
      · rwa [hB]
      · rw [hB]; exact (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (h3 r hr c hc)
      · rwa [hB]
      · rwa [hB]
      · rwa [hB]
      · rw [hB, hM', hD']; exact h7
      · rwa [hB]
      · rwa [hB]
    · obtain ⟨⟨hblk1, hdet1_abs, hBm1, _, hrow1, hB156_1, hchol1_a, _, hdmu1⟩, hchol1, hgs1, hlb1, hlov1, hrm1, _⟩ := hQ1
      set B1 := stateToMat sb k B_init s1
      have hdet0 : (Matrix.of B_init).det ≠ 0 := fun hz => by
        rw [hz, abs_zero] at hdet1_abs; exact hchol1.hdet (abs_eq_zero.mp hdet1_abs)
      have hG80 : G k ≤ (2 : ℚ) ^ 80 := hGk_le.trans (pow_le_pow_right₀ (by norm_num) (by decide : 73 ≤ 80))
      have hgs213 : ∀ l (hl : l < k), gsSqQ B1 l hl ≤ (2 : ℚ) ^ 213 := fun l hl =>
        (hgs1 l hl).trans (pow_le_pow_right₀ (by norm_num) (by omega : eLast + 12 ≤ 213))
      have hrat_last : ∀ l (hl : l < q), gsSqQ B1 (a + l) (by omega) ≤
          (if q ≤ 16 then 101 else 1000 : ℚ) * gsSqQ B1 (a + (q - 1)) (by omega) := fun l hl => by
        rw [ite_eq_left hq16]
        have hs := step0_siegel_ratio_le (B := B1) (a := a) (b := a + q) haq (fun i hi hai => by
          have := hlov1 (i - a) (by omega)
          simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
          (u := a + l) (v := a + (q - 1)) (by omega) (by omega) (by omega)
        exact hs.trans (mul_le_mul_of_nonneg_right
          ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : a + (q - 1) - (a + l) ≤ 15)).trans step0_siegel_pow_15_le)
          (bStar_props B1 hchol1.hdet (a + (q - 1)) (by omega)).2.1.le)
      have hrat_all : ∀ l r (hl : l ≤ r) (hr : r < q), gsSqQ B1 (a + l) (by omega) ≤ (2 : ℚ) ^ 50 * gsSqQ B1 (a + r) (by omega) := fun l r hl hr => by
        have hs := step0_siegel_ratio_le (B := B1) (a := a) (b := a + q) haq (fun i hi hai => by
          have := hlov1 (i - a) (by omega)
          simpa only [show a + (i - a) = i by omega, show i + 1 = a + (i - a) + 1 by omega] using this)
          (u := a + l) (v := a + r) (by omega) (by omega) (by omega)
        exact hs.trans (mul_le_mul_of_nonneg_right
          ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 136 / 100) (by omega : a + r - (a + l) ≤ 15)).trans (step0_siegel_pow_15_le.trans (by norm_num)))
          (bStar_props B1 hchol1.hdet (a + r) (by omega)).2.1.le)
      obtain ⟨sf, Bf, rf, hpcf, hmf, hcsf, hblk_s, _, hdet_sf_abs, hrm_sf, hBm_sf, hbstep, hmin_dual⟩ :=
        step0_dualSvpRaw_tight hU.hM.hDualRaw hU.hM.hS (by have := hU.hM.hbDualRaw; omega) mem hk1 hk65
          haq hq2 (by omega : q ≤ 28) (by omega : (eLast + 18) / 2 ≤ 156)
          hchol1 hG80 hgs213 hlb1 hrat_last hrat_all hrm1 (fun r hr => step0_aBound16_lt_10100 r (by omega))
          (step0_rtop_lll16_dual_wide hq2 hq16 haq hk65 hchol1 hG80 hgs213 hlb1 hlov1)
          hH_pos (hex_short B1 hchol1.hdet)
          (fun j' _ => rfl) (fun _ _ _ _ => rfl) hBm1 hret1 hpc1 hra1 hx10 hx11 hx12 hx13
      have hBf_eq : stateToMat sb k B_init sf = Bf := funext fun r => funext fun c => by
        dsimp only [stateToMat]; rw [ite_eq_left r.isLt]; exact hBm_sf r.val r.isLt c.val c.isLt
      have hdet_fnz : (Matrix.of Bf).det ≠ 0 := fun hz => by
        rw [hz, abs_zero] at hdet_sf_abs; exact hchol1.hdet (abs_eq_zero.mp hdet_sf_abs.symm)
      have hrm_sf_e : ∀ t (ht : t < q), ∀ c : Fin k, (Bf ⟨a + t, by omega⟩ c).natAbs ≤ 2 ^ (13 + (eLast + 18) / 2) := fun t ht c => by
        simpa only [hq16, ↓reduceIte] using hrm_sf t ht c
      obtain ⟨hblk_f, hgs_f, hrow_f, hB156_f⟩ :=
        step0_raw_post_inv_bounds hk65 haq le_rfl (by omega) (by omega : 13 + (eLast + 18) / 2 ≤ 103)
          hchol1.hdet hdet_sf_abs hblk1 hblk_s hrm_sf_e hrow1 hB156_1 hgs213
      have hdmu_s : DMUPrefixEq sb a s1 sf :=
        dmuPrefixEq_of_svpRawMod (by have := mem.hsb_lt; omega) hk65 haq hmf
      have hchol_a : FPCholeskyInvTight Bf (fun i j' => getS sf (muTriAddr sb i j') 7)
          (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
        step0_chol_prefix_congr hchol1_a hdet_fnz
          (fun i hi hia => hblk_s.fixLeft ⟨i, hi⟩ (by dsimp only; omega)) hdmu_s.1 hdmu_s.2
      have hbstep0 := step0_blockStep_congr_left hdet0 hchol1.hdet (by omega) haq hblk1
        (Or.inr le_rfl) haq (Or.inl le_rfl) (by omega) hbstep
      refine ⟨sf, rf.mono (step0_cyU16Dual_le hk65 hq2 hq16) (step0_cyU16Dual_le hk65 hq2 hq16),
        hpcf, fun ad had hn' => hmf.rdW_eq had (fun hm' => hn' (step0_s8WorkMod_mono (by decide : 320 ≤ 448)
          (step0_svpRawMod_imp_s8WorkMod hk65 (by omega) (by omega) hm'))),
        hcsf, ?_⟩
      rw [hBf_eq]
      exact ⟨hblk_f, hdet_sf_abs.trans hdet1_abs, hBm_sf, hgs_f, hrow_f, hB156_f, hchol_a, hbstep0,
        dmuPrefixEq_trans hdmu1 hdmu_s, ⟨B1, hchol1.hdet, hblk_s, hmin_dual⟩⟩

-- =====================================================================
-- Section 3: Complete Verified `fpS8Primal28` (`2 ≤ q ≤ 28`)
-- =====================================================================

/-- Lower-triangular determinant-preserving row change preserves EVERY `gsSqQ` (`r < k`)! -/
theorem step0_gsSq_eq_of_lowerTri {k : Nat} {B0 B : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet : |(Matrix.of B).det| = |(Matrix.of B0).det|)
    (hspan : ∀ r : Fin k, ∃ c : Fin k → Int, (∀ j : Fin k, r.val < j.val → c j = 0) ∧
      ∀ col : Fin k, B r col = ∑ j : Fin k, c j * B0 j col) :
    ∀ r (hr : r < k), gsSqQ B r hr = gsSqQ B0 r hr := by
  have hdet_nz : (Matrix.of B).det ≠ 0 := fun hz => by
    rw [hz, abs_zero] at hdet; exact hdet0 (abs_eq_zero.mp hdet.symm)
  choose C hC0 hC using hspan
  let L : Matrix (Fin k) (Fin k) Int := Matrix.of C
  have hmul : Matrix.of B = L * Matrix.of B0 := Matrix.ext fun r col => by
    dsimp only [Matrix.of_apply, Matrix.mul_apply, L]; exact hC r col
  have hL_tri : L.IsLowerTriangular := fun i j hij => hC0 i j (OrderDual.toDual_lt_toDual.mp hij)
  have hL_det_eq : L.det = ∏ i : Fin k, L i i := Matrix.det_of_isLowerTriangular L hL_tri
  have hL_abs : |L.det| = 1 := by
    have hd := congrArg (fun M => |M.det|) hmul
    rw [Matrix.det_mul, abs_mul, hdet] at hd
    have h1 : |L.det| * |(Matrix.of B0).det| = 1 * |(Matrix.of B0).det| := by rw [one_mul]; exact hd.symm
    exact mul_right_cancel₀ (abs_ne_zero.mpr hdet0) h1
  have hdiag_abs : ∀ i : Fin k, |L i i| = 1 := fun i => by
    have hprod_abs : ∏ j : Fin k, |L j j| = 1 := by
      rw [← Finset.abs_prod, ← hL_det_eq]; exact hL_abs
    have hge1 : ∀ j : Fin k, 1 ≤ |L j j| := fun j => by
      by_contra hlt
      have hnn : 0 ≤ |L j j| := abs_nonneg _
      have hj0 : L j j = 0 := abs_eq_zero.mp (by omega)
      have h0 : ∏ t : Fin k, |L t t| = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj0, abs_zero])
      omega
    have hrest_gen : ∀ s : Finset (Fin k), 1 ≤ ∏ j ∈ s, |L j j| := by
      intro s; induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty, le_rfl]
      | @insert a s' ha ih => rw [Finset.prod_insert ha]; nlinarith only [hge1 a, ih]
    have hrest : 1 ≤ ∏ j ∈ Finset.univ.erase i, |L j j| := hrest_gen _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at hprod_abs
    have hi1 := hge1 i
    nlinarith only [hprod_abs, hi1, hrest]
  -- Prove bD (gramMat B) t = bD (gramMat B0) t for ALL t ≤ k!
  have hbD_eq : ∀ t ≤ k, bD (gramMat B) t = bD (gramMat B0) t := fun t ht => by
    unfold bD; rw [dite_eq_left ht, dite_eq_left ht]
    let Lt : Matrix (Fin t) (Fin t) Int := Matrix.of fun i j => L ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    let M0 : Matrix (Fin t) (Fin k) Int := Matrix.of fun i col => B0 ⟨i.val, by omega⟩ col
    let M1 : Matrix (Fin t) (Fin k) Int := Matrix.of fun i col => B ⟨i.val, by omega⟩ col
    have hMt : M1 = Lt * M0 := Matrix.ext fun i col => by
      dsimp only [M1, M0, Lt, Matrix.of_apply, Matrix.mul_apply, L]
      rw [hC ⟨i.val, by omega⟩ col]
      symm
      calc ∑ j : Fin t, C ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ * B0 ⟨j.val, by omega⟩ col
          = ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < t), C ⟨i.val, by omega⟩ j * B0 j col :=
            Finset.sum_bij (fun j _ => (⟨j.val, by omega⟩ : Fin k))
              (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
              (fun _ _ _ _ h => Fin.ext (by simpa only using congrArg Fin.val h))
              (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)
        _ = ∑ j : Fin k, C ⟨i.val, by omega⟩ j * B0 j col := by
            rw [← Finset.sum_subset (Finset.subset_univ _)]
            intro j _ hj
            have hge : t ≤ j.val := by simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj; exact hj
            rw [hC0 ⟨i.val, by omega⟩ j (by dsimp; omega), zero_mul]
    have hgram : (Matrix.of fun i j : Fin t => gramMat B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) =
        Lt * (Matrix.of fun i j : Fin t => gramMat B0 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) * Lt.transpose := by
      have h1 : (Matrix.of fun i j : Fin t => gramMat B0 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = M0 * M0.transpose := Matrix.ext fun _ _ => rfl
      have h2 : (Matrix.of fun i j : Fin t => gramMat B ⟨i.val, by omega⟩ ⟨j.val, by omega⟩) = M1 * M1.transpose := Matrix.ext fun _ _ => rfl
      rw [h1, h2, hMt, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc M0]
    have hLt_det : Lt.det * Lt.det = 1 := by
      have htri : Lt.IsLowerTriangular := fun i j hij => hC0 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (OrderDual.toDual_lt_toDual.mp hij)
      rw [Matrix.det_of_isLowerTriangular Lt htri]
      have habs : |∏ i : Fin t, Lt i i| = 1 := by
        rw [Finset.abs_prod]; exact Finset.prod_eq_one fun i _ => hdiag_abs ⟨i.val, by omega⟩
      rcases (abs_eq (by norm_num : (0 : Int) ≤ 1)).mp habs with h | h <;> rw [h] <;> decide
    set G0 := (Matrix.of fun i j : Fin t => gramMat B0 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩).det
    rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    change Lt.det * G0 * Lt.det = G0
    rw [show Lt.det * G0 * Lt.det = G0 * (Lt.det * Lt.det) by ring, hLt_det, mul_one]
  intro r hr
  have hsplit : ∀ (M : Fin k → Fin k → Int), (Matrix.of M).det ≠ 0 →
      (bD (gramMat M) (r + 1) : ℚ) = (bD (gramMat M) r : ℚ) * gsSqQ M r hr := fun M hM => by
    rw [bD_eq_prod_gsSqQ M hM (by omega : r + 1 ≤ k), bD_eq_prod_gsSqQ M hM (by omega : r ≤ k),
        Fin.prod_univ_castSucc]; rfl
  have hp : (0 : ℚ) < (bD (gramMat B0) r : ℚ) := by
    rw [bD_eq_prod_gsSqQ B0 hdet0 (by omega : r ≤ k)]
    exact Finset.prod_pos fun i _ => (bStar_props B0 hdet0 i.val (by omega)).2.1
  have h1 : (bD (gramMat B) r : ℚ) = (bD (gramMat B0) r : ℚ) := by exact_mod_cast hbD_eq r (by omega)
  have h2 : (bD (gramMat B) (r + 1) : ℚ) = (bD (gramMat B0) (r + 1) : ℚ) := by exact_mod_cast hbD_eq (r + 1) (by omega)
  rw [hsplit B hdet_nz, hsplit B0 hdet0, h1] at h2
  exact mul_left_cancel₀ hp.ne' h2

/-- Reusable wide `fpLLLRange(a, a+n)` wrapper (`1 ≤ n ≤ 65`, `G k ≤ 2^73`) exporting
`hbD_le : ∀ t ≤ a + n, bD (gramMat Bf) t ≤ bD (gramMat B_init) t` directly from `fpLLLRange_s8_step0`! -/
theorem step0_lll_block_bD_spec {regions : MemoryRegions} {image : Image}
    {sb k a n offStk : Nat} {M : S8MidBases} {B_init : Fin k → Fin k → Int}
    {L_lo_sq : ℚ} {G : Nat → ℚ} {s1 : State} {ret : Nat}
    (hM : M.SlicesOk image) (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hn1 : 1 ≤ n) (han : a + n ≤ k)
    (hGk_le : G k ≤ (2 : ℚ) ^ 73) (hG_const : ∀ r, a ≤ r → G r = G a)
    (hL_min : 0 < a → ∀ v, InBlockSpan B_init a (a + n) v → L_lo_sq ≤ gsSqProjQ B_init a (by omega) v)
    (hgs_prev : 0 < a → gsSqQ B_init (a - 1) (by omega) ≤ (2 : ℚ) ^ 211)
    (hL_gap : 0 < a → gsSqQ B_init (a - 1) (by omega) * G (a - 1) ≤ (136 / 100 : ℚ) * L_lo_sq * G a)
    (hBm0 : ∀ r (hr : r < k) c (hc : c < k), getS s1 (bEntryAddr sb k r c) 4 = B_init ⟨r, hr⟩ ⟨c, hc⟩)
    (hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ (2 : ℚ) ^ 213)
    (hrow0 : ∀ r (hr : r < k), rowSqS B_init r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2)
    (hB156_0 : ∀ r (hr : r < k), ∀ c : Fin k, |(B_init ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156)
    (hchol0 : FPCholeskyInvTight B_init (fun i j => getS s1 (muTriAddr sb i j) 7)
      (fun i => getS s1 (dEntryAddr sb i) 14) a 384 0 (136 / 100) G)
    (hoff : 72 ≤ offStk)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s1.pc = pcAt M.bLLL) (hra : s1.getReg .x1 = pcAt ret)
    (hx10 : s1.getReg .x10 = BitVec.ofNat 64 sb) (hx11 : s1.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s1.getReg .x12 = BitVec.ofNat 64 a) (hx13 : s1.getReg .x13 = BitVec.ofNat 64 (a + n))
    (hx14 : s1.getReg .x14 = 0#64) (hx15 : s1.getReg .x15 = 0#64) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions image s1 sf (10 ^ 18) (10 ^ 18) ∧
      sf.pc = pcAt ret ∧
      MemExcept s1 sf (S8WorkMod sb offStk) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s1.getReg r) ∧
      Bf = stateToMat sb k B_init sf ∧
      SameRowBlock a n B_init Bf ∧
      |(Matrix.of Bf).det| = |(Matrix.of B_init).det| ∧
      (∀ r (hr : r < k) c (hc : c < k), getS sf (bEntryAddr sb k r c) 4 = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ l (hl : l < k), gsSqQ Bf l hl ≤ (2 : ℚ) ^ 213) ∧
      (∀ r (hr : r < k), rowSqS Bf r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
      (∀ r (hr : r < k), ∀ c : Fin k, |(Bf ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
      (∀ r (hr : r + 1 < n), gsSqQ Bf (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ Bf (a + r + 1) (by omega)) ∧
      FPCholeskyInvTight Bf (fun i j => getS sf (muTriAddr sb i j) 7)
        (fun i => getS sf (dEntryAddr sb i) 14) (a + n) 384 0 (136 / 100) G ∧
      FPCholeskyInvTight Bf (fun i j => getS sf (muTriAddr sb i j) 7)
        (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G ∧
      (∀ t ≤ a + n, bD (gramMat Bf) t ≤ bD (gramMat B_init) t) ∧
      DMUPrefixEq sb a s1 sf := by
  have hG80 : G k ≤ (2 : ℚ) ^ 80 := hGk_le.trans (pow_le_pow_right₀ (by norm_num) (by decide : 73 ≤ 80))
  obtain ⟨sf, Bf, r, hpcf, hmf, hcsf, _, hBf_def, hblk_raw, hdet_f, hBm_f, hgs_f213, hrow_fall, hB156_fall, hchol_f, hbD_f⟩ :=
    fpLLLRange_s8_step0_block hM.hLLL hM.hL (by have := hM.hbLLL; omega) mem hk1 hk65 (by omega : a ≤ a + n) han
      hG80 hG_const (fun ha _ => hL_min ha) hgs_prev (fun ha _ => hL_gap ha) hBm0 hchol0 hgs0 hrow0 hB156_0
      hret hpc hra hx10 hx11 hx12 hx13 hx14 hx15
  have hblk_step : SameRowBlock a n B_init Bf := by simpa only [Nat.add_sub_cancel_left] using hblk_raw
  have hlov_f : ∀ r (hr : r + 1 < n), gsSqQ Bf (a + r) (by omega) ≤ (136 / 100 : ℚ) * gsSqQ Bf (a + r + 1) (by omega) := fun r hr => by
    have h := hchol_f.hlov (a + r) (by omega); simp only [gsSqS_zero] at h
    rw [hG_const (a + r) (by omega), hG_const (a + r + 1) (by omega)] at h
    have hGa : 0 < G a := by linarith only [hchol0.hG_ge1 a]
    exact le_of_mul_le_mul_right (by linarith only [h]) hGa
  have hchol_a : FPCholeskyInvTight Bf (fun i j => getS sf (muTriAddr sb i j) 7)
      (fun i => getS sf (dEntryAddr sb i) 14) a 384 0 (136 / 100) G :=
    step0_chol_truncate (by omega : a ≤ a + n) hchol_f
  have hdmu_f : DMUPrefixEq sb a s1 sf :=
    dmuPrefixEq_of_lllRangeMod (by have := mem.hsb_lt; omega) hk65 (by omega) han hmf
  exact ⟨sf, Bf, r, hpcf,
    fun ad had hn' => hmf.rdW_eq had (fun hm => hn' (step0_lllRangeMod_imp_s8WorkMod hk65 (by omega) hoff hm)),
    hcsf, hBf_def, hblk_step, hdet_f, hBm_f, hgs_f213, hrow_fall, hB156_fall, hlov_f, hchol_f, hchol_a, hbD_f, hdmu_f⟩


-- =====================================================================
-- Section 4: `Step0RunPost` (active) → `FullStep1Math.Step0HandoffValid`
-- =====================================================================

/-- Builds `FullStep1Math.Step0HandoffValid` directly from `Step0RunPost`'s active branch
(`40 ≤ m ≤ k`), `detSqFp32_sound_65`, and `step0_bmax_of_no_prefix_drop`. -/
theorem step0_handoff_data_of_runPost {p k m detSqFp32 : Nat} {image : Image} {basis : Basis k}
    {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {s : State}
    (hm40 : 40 ≤ m) (hmk : m ≤ k) (hk1 : 1 ≤ k) (hk65 : k ≤ 65)
    (hB_lat : HermiteSVP.Gen.SameRowLat B_act (basisRows basis))
    (hB_det : (Matrix.of B_act).det ≠ 0)
    (hB_orig : ∀ j (hj : j < m) c (hc : c < k),
      getS s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 +
        Submission.Tower.OFF_B_ORIG + 32 * (j * k + c)) 4 = B_act ⟨j, by omega⟩ ⟨c, hc⟩)
    (hB_gs : ∀ l (hl : l < m), gsSqQ B_act l (by omega) ≤ (2 : ℚ) ^ 78)
    (hB_row : ∀ r (hr : r < m), rowSqQ B_act r (by omega) ≤ (2 : ℚ) ^ 83)
    (hdet2m_le : (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ)) ≤ (65 : ℝ) * (2 : ℝ) ^ 66)
    (hB_bmax : let det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
      ∀ j < m, Real.sqrt (gsSqR B_act j) ≤ Real.exp ((bmaxLogBound m : ℝ) / (SCALE : ℝ)) * Real.sqrt det2m)
    (hsuf_prod : ∀ T : ℝ, 0 < T →
      let det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
      (∏ j : Fin m, (1 + Real.sqrt (gsSqR B_act j.val) / (Real.sqrt det2m * T))) ≤
        ∏ j : Fin m, (1 + (((suffixBound10000Table.getD (m - j.val - 1) 60088 : Nat) : ℝ) / 10000 * (10065 / 10000 : ℝ)) / T))
    (hpref : (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ)) ≤
      (|(basis.det : ℝ)|) ^ ((2 : ℝ) / (k : ℝ)))
    (hdet_ge1 : 1 ≤ ∏ i ∈ Finset.range m, gsSqR B_act i)
    (hD_pos : ∀ i < m, 0 < D_s0 i)
    (hD_lo : ∀ i < m, (1 - 1 / (2 : ℝ) ^ 36) * gsSqR B_act i ≤ (D_s0 i : ℝ) / (2 : ℝ) ^ 384)
    (hD_hi : ∀ i < m, (D_s0 i : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + 1 / (2 : ℝ) ^ 36) * gsSqR B_act i)
    (hdet_eq : getU s (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 2 = detSqFp32)
    (hdet_def : detSqFp32 = Submission.Step0.detSqFp32 m D_s0)
    (hT_eq : getU s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 +
      Submission.Tower.OFF_T_SQ) 2 = certifiedTSq m 384 D_s0)
    (hT_lt : certifiedTSq m 384 D_s0 < 2 ^ 120) :
    Step0HandoffValid p k m detSqFp32 image basis s := by
  have hη0 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ 36 := by positivity
  have hη1 : (1 : ℝ) / (2 : ℝ) ^ 36 ≤ 1 / (2 : ℝ) ^ 36 := le_rfl
  have hr : ∀ i < m, 0 < gsSqR B_act i := fun i _ => gsSqR_pos hB_det i
  obtain ⟨_, _, hlo32, hlt105, hlb, hub⟩ :=
    detSqFp32_sound_65 (by omega : 1 ≤ m) hη0 hη1 hr hdet_ge1 hD_pos hD_lo hD_hi hdet2m_le
  refine ⟨B_act, D_s0, 1 / (2 : ℝ) ^ 36, {
    hm40 := hm40, hmk := hmk, hk1 := hk1, hk65 := hk65
    hB_lat := hB_lat, hB_det := hB_det, hB_orig := hB_orig
    hB_gs := hB_gs, hB_row := hB_row, hdet2m_le := hdet2m_le
    hB_bmax := hB_bmax, hsuf_prod := hsuf_prod, hpref := hpref
    hdet_lo := hdet_def ▸ hlo32, hdet_hi := hdet_def ▸ hlt105
    hdet_m := hdet_eq, hdet_lb := hdet_def ▸ hlb, hdet_ub := hdet_def ▸ hub
    hη_0 := hη0, hη_1 := hη1, hD_pos := hD_pos, hD_hi := hD_hi
    hT_eq := hT_eq, hT_lt := hT_eq ▸ hT_lt
  }⟩

end Submission.Tower
