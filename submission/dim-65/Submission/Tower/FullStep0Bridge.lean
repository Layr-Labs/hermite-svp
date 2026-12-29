import Submission.Tower.FullStep0BridgeSub
import Submission.Tower.FullStep0RunSpec
import Submission.Tower.FullImage

/-!
# Complete Verified Step 0 Bridge (`FullStep0Bridge`)

Instantiates `Step0Run` (`step0RunCode`) on `FullImage.fullImage` across ALL `1 ≤ k ≤ p ≤ 65`
and ALL eligible `RiscvDimensionInput p basis`, exporting:
- **`fullStep0_run_spec`**: Matches `TrialLoopModel.Step0Step1Contract.step0_spec` verbatim:
  runs `step0RunCode` in `≤ STEP0_MAX_CYC` cycles, modifies ONLY `Step0Written sb outPtr k`,
  preserves all `IsCalleeSaved` registers, and yields EITHER:
  - Early HSVP solution (`x10 = 1#64 ∧ HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec sf outPtr k)`), OR
  - Active reduced prefix (`40 ≤ m ≤ k`, `2^32 ≤ detSqFp32 < 2^105`, `x10 = 0#64`,
    `x11 = m`, `sb[0..16) = detSqFp32`, and `Step0HandoffValid p k m detSqFp32 fullImage basis sf`)!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open Real
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP HermiteSVP.Blichfeldt
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.AnthropicLattice.FPDBKZ HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0 Submission.Step0.UVecDim65Cert

-- =====================================================================
-- Section 1: Pure-Math & Cholesky Helper Bridges
-- =====================================================================

private theorem genSameRowLat_of_fp {k : Nat} {B0 B1 : Fin k → Fin k → Int}
    (h : FPBridge.SameRowLat B0 B1) : Gen.SameRowLat B1 B0 :=
  ⟨fun i => by obtain ⟨c, hc⟩ := h.2 i; exact ⟨c, hc⟩,
   fun i => by obtain ⟨c, hc⟩ := h.1 i; exact ⟨c, hc⟩⟩

private theorem gsSqQ_zero_ge_one {k : Nat} {B : Fin k → Fin k → Int}
    (hk1 : 1 ≤ k) (hdet : (Matrix.of B).det ≠ 0) :
    (1 : ℚ) ≤ gsSqQ B 0 hk1 := by
  have h0 : gsSqQ B 0 hk1 = ((∑ c : Fin k, B ⟨0, hk1⟩ c ^ 2 : Int) : ℚ) := by
    rw [← gsR_self B hdet hk1, gsR_eq_cholesky B hk1 hk1]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, gramMat, Matrix.of_apply, Int.cast_sum, sq]
  rw [h0]
  have hpos : (0 : ℚ) < ((∑ c : Fin k, B ⟨0, hk1⟩ c ^ 2 : Int) : ℚ) := by
    rw [← h0]; exact (bStar_props B hdet 0 hk1).2.1
  have hposZ : (0 : Int) < ∑ c : Fin k, B ⟨0, hk1⟩ c ^ 2 := by exact_mod_cast hpos
  exact_mod_cast (show (1 : Int) ≤ ∑ c : Fin k, B ⟨0, hk1⟩ c ^ 2 by omega)

private theorem gsSqQ_zero_eq_squaredNorm {k : Nat} {B : Fin k → Fin k → Int}
    (hk1 : 1 ≤ k) (hdet : (Matrix.of B).det ≠ 0) :
    gsSqR B 0 = (squaredNorm (B ⟨0, hk1⟩) : ℝ) := by
  unfold gsSqR squaredNorm
  rw [dite_eq_left (by omega : 0 < k), ← gsR_self B hdet hk1, gsR_eq_cholesky B hk1 hk1]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, gramMat, Matrix.of_apply,
    Rat.cast_sum, Rat.cast_intCast, Int.cast_sum, sq]

private theorem prod_gsSqR_eq_of_sameRowBlock {k a n : Nat} {B0 B1 : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (han : a + n ≤ k) (hblk : SameRowBlock a n B0 B1) :
    ∏ i ∈ Finset.range (a + n), gsSqR B1 i = ∏ i ∈ Finset.range (a + n), gsSqR B0 i := by
  have hR0 : (rowToCol B0).det ≠ 0 := by unfold rowToCol; rw [Matrix.det_transpose]; exact hdet0
  obtain ⟨U, hU, hEq⟩ := hblk.exists_blockUnimodular hR0
  have hR1 : (rowToCol B1).det ≠ 0 := by rw [hEq]; exact SameLattice.det_ne_zero ⟨U, hU.unimodular, rfl⟩ hR0
  have hdet1 : (Matrix.of B1).det ≠ 0 := by rw [← Matrix.det_transpose]; exact hR1
  have hconv : ∀ (B : Fin k → Fin k → Int), (Matrix.of B).det ≠ 0 →
      ∏ i ∈ Finset.range (a + n), gsSqR B i = vol (rowToCol B) (a + n) := fun B hB => by
    have hRB : (rowToCol B).det ≠ 0 := by unfold rowToCol; rw [Matrix.det_transpose]; exact hB
    have hv := vol_div_eq_prod_gsSq hRB 0 (a + n)
    rw [vol_zero, div_one, Nat.zero_add] at hv
    rw [hv]; refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i < k := by have := Finset.mem_range.mp hi; omega
    rw [Nat.zero_add, gsSq_rowToCol_eq_gsSqQ B hB hi']
    unfold gsSqR; rw [dite_eq_left hi']
  rw [hconv B1 hdet1, hconv B0 hdet0, hEq, hU.vol_eq_of_ge (rowToCol B0) le_rfl]

private theorem gsSqQ_eq_of_sameRowBlock_ge {k a n l : Nat} {B0 B1 : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (han : a + n ≤ k) (hblk : SameRowBlock a n B0 B1)
    (hl : a + n ≤ l) (hlk : l < k) :
    gsSqQ B1 l hlk = gsSqQ B0 l hlk := by
  have hR0 : (rowToCol B0).det ≠ 0 := by unfold rowToCol; rw [Matrix.det_transpose]; exact hdet0
  obtain ⟨U, hU, hEq⟩ := hblk.exists_blockUnimodular hR0
  have hR1 : (rowToCol B1).det ≠ 0 := by rw [hEq]; exact SameLattice.det_ne_zero ⟨U, hU.unimodular, rfl⟩ hR0
  have hdet1 : (Matrix.of B1).det ≠ 0 := by rw [← Matrix.det_transpose]; exact hR1
  have hgsR : gsSq (rowToCol B1) l = gsSq (rowToCol B0) l := by
    have h1 := vol_div_eq_prod_gsSq hR1 l 1
    have h0 := vol_div_eq_prod_gsSq hR0 l 1
    rw [Finset.prod_range_one] at h1 h0; simp only [Nat.add_zero] at h1 h0
    rw [← h1, ← h0, hEq, hU.vol_eq_of_ge (rowToCol B0) (by omega), hU.vol_eq_of_ge (rowToCol B0) hl]
  rw [gsSq_rowToCol_eq_gsSqQ B1 hdet1 hlk, gsSq_rowToCol_eq_gsSqQ B0 hdet0 hlk] at hgsR
  exact_mod_cast hgsR

private theorem gsSqQ_eq_of_sameRowBlock_lt {k a n l : Nat} {B0 B1 : Fin k → Fin k → Int}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet1 : (Matrix.of B1).det ≠ 0)
    (hblk : SameRowBlock a n B0 B1) (hl : l < a) (hlk : l < k) :
    gsSqQ B1 l hlk = gsSqQ B0 l hlk :=
  step0_gsSq_congr_prefix hdet0 hdet1 hlk fun j hj hjl => hblk.fixLeft ⟨j, hj⟩ (by dsimp only; omega)

private theorem fpCholeskyTight_D_bounds {k m : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk65 : k ≤ 65) (hm_k : m ≤ k)
    (hchol : FPCholeskyInvTight B MU D m 384 0 (136 / 100) (fun _ => 1)) :
    (∀ i < m, 0 < D i) ∧
    (∀ i < m, (1 - 1 / (2 : ℝ) ^ 36) * gsSqR B i ≤ ((D i).toNat : ℝ) / (2 : ℝ) ^ 384) ∧
    (∀ i < m, ((D i).toNat : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + 1 / (2 : ℝ) ^ 36) * gsSqR B i) := by
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hsm_all : ∀ i < m, (37 / 10 : ℝ) ^ i / (2 : ℝ) ^ 384 ≤ 1 / (2 : ℝ) ^ 36 := fun i hi => by
    have h1 : (37 / 10 : ℝ) ^ i ≤ (4 : ℝ) ^ 65 :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (37 / 10 : ℝ) ≤ 4) i).trans
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have h2 : (4 : ℝ) ^ 65 = (2 : ℝ) ^ 130 := by
      have : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [this, ← pow_mul]
    rw [div_le_div_iff₀ hP_pos (by positivity)]
    calc (37 / 10 : ℝ) ^ i * (2 : ℝ) ^ 36
        ≤ (2 : ℝ) ^ 130 * (2 : ℝ) ^ 36 := mul_le_mul_of_nonneg_right (h2 ▸ h1) (by positivity)
      _ = (2 : ℝ) ^ 166 := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide)
      _ = 1 * (2 : ℝ) ^ 384 := (one_mul _).symm
  have hband : ∀ i < m,
      (1 - 1 / (2 : ℝ) ^ 36) * gsSqR B i ≤ (D i : ℝ) / (2 : ℝ) ^ 384 ∧
      (D i : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + 1 / (2 : ℝ) ^ 36) * gsSqR B i := fun i hi => by
    have hik : i < k := by omega
    have herrQ := hchol.hD_err i hi
    have herrR : |(D i : ℝ) / (2 : ℝ) ^ 384 - gsSqR B i| ≤
        ((37 / 10 : ℝ) ^ i / (2 : ℝ) ^ 384) * gsSqR B i := by
      have hcast := (Rat.cast_le (K := ℝ)).mpr herrQ
      have hgs_eq : (gsSqS B i hik 0 : ℝ) = gsSqR B i := by
        unfold gsSqS gsSqR; rw [pow_zero, div_one, dite_eq_left hik]
      simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast,
        Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one, one_mul, hgs_eq] using hcast
    have hsm := mul_le_mul_of_nonneg_right (hsm_all i hi) (gsSqR_pos hchol.hdet i).le
    have hab := abs_le.mp (herrR.trans hsm)
    exact ⟨by linarith only [hab.1], by linarith only [hab.2]⟩
  have hpos : ∀ i < m, 0 < D i := fun i hi => by
    have hlo := (hband i hi).1
    have h1m : (0 : ℝ) < 1 - 1 / (2 : ℝ) ^ 36 := by norm_num
    have hD_pos_R : (0 : ℝ) < (D i : ℝ) :=
      (div_pos_iff_of_pos_right hP_pos).mp (lt_of_lt_of_le (mul_pos h1m (gsSqR_pos hchol.hdet i)) hlo)
    exact_mod_cast hD_pos_R
  refine ⟨hpos, fun i hi => ?_, fun i hi => ?_⟩
  · have hcast : ((D i).toNat : ℝ) = (D i : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (hpos i hi).le
    rw [hcast]; exact (hband i hi).1
  · have hcast : ((D i).toNat : ℝ) = (D i : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (hpos i hi).le
    rw [hcast]; exact (hband i hi).2

private theorem getU_dEntry_eq_toNat {sb i : Nat} {s : State}
    (hpos : 0 < getS s (dEntryAddr sb i) 14) :
    getU s (dEntryAddr sb i) 14 = (getS s (dEntryAddr sb i) 14).toNat := by
  have htop : (rdW s (dEntryAddr sb i + 8 * 13)).toNat < 2 ^ 63 := by
    by_contra hge
    have h1 := getS_eq_getU_sub_sign s (dEntryAddr sb i) 14 (by decide)
    rw [show 14 - 1 = 13 by decide, if_neg hge] at h1
    have hlt : (getU s (dEntryAddr sb i) 14 : Int) < (2 : Int) ^ 896 := by
      exact_mod_cast getU_lt s (dEntryAddr sb i) 14
    omega
  have heq := getS_eq_getU_sub_sign s (dEntryAddr sb i) 14 (by decide)
  rw [show 14 - 1 = 13 by decide, if_pos htop, Int.sub_zero] at heq
  omega

private theorem certifiedTSq_lt_two_pow_120_of_le_65 {m : Nat} {D : Nat → Nat} {r_sq : Nat → ℝ} {η : ℝ}
    (hm : 1 ≤ m) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / (2 : ℝ) ^ 36)
    (hr : ∀ i < m, 0 < r_sq i) (hdet_ge1 : 1 ≤ ∏ i ∈ Finset.range m, r_sq i)
    (hD_pos : ∀ i < m, 0 < D i)
    (hD_hi : ∀ i < m, (D i : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + η) * r_sq i)
    (hdet_hi : (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ)) ≤ (65 : ℝ) * (2 : ℝ) ^ 66) :
    certifiedTSq m 384 D < 2 ^ 120 := by
  have hT := certifiedTSq_le_gamma_sq (m := m) (P := 384) hm hη0 hη1 hr hdet_ge1 hD_pos hD_hi
  have hgam : ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 ≤ 9 := by
    unfold GAMMA_NUM GAMMA_DEN; norm_num
  have hR : (certifiedTSq m 384 D : ℝ) < ((2 ^ 120 : Nat) : ℝ) := by
    have h1 : (9 : ℝ) * ((65 : ℝ) * (2 : ℝ) ^ 66) < (2 : ℝ) ^ 120 := by
      have h585 : (9 : ℝ) * 65 < (2 : ℝ) ^ 10 := by norm_num
      calc (9 : ℝ) * ((65 : ℝ) * (2 : ℝ) ^ 66)
          = (9 * 65 : ℝ) * (2 : ℝ) ^ 66 := by ring
        _ < (2 : ℝ) ^ 10 * (2 : ℝ) ^ 66 := mul_lt_mul_of_pos_right h585 (by positivity)
        _ = (2 : ℝ) ^ 76 := by rw [← pow_add]
        _ ≤ (2 : ℝ) ^ 120 := pow_le_pow_right₀ (by norm_num) (by decide)
    have hnn : 0 ≤ (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ)) :=
      Real.rpow_nonneg (Finset.prod_nonneg fun i hi => (hr i (Finset.mem_range.mp hi)).le) _
    have h2 : ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 *
        (∏ i ∈ Finset.range m, r_sq i) ^ ((1 : ℝ) / (m : ℝ)) ≤ 9 * ((65 : ℝ) * (2 : ℝ) ^ 66) :=
      mul_le_mul hgam hdet_hi hnn (by norm_num)
    exact (hT.trans h2).trans_lt (h1.trans_eq (by rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_pow]))
  exact_mod_cast hR

private theorem hermite_and_int64_of_gsSq0_le {k : Nat} {basis : Basis k} {B : Fin k → Fin k → Int}
    {det2m : ℝ} (hk1 : 1 ≤ k) (hlat : Gen.SameRowLat B (basisRows basis)) (hdet : (Matrix.of B).det ≠ 0)
    (hgs0 : gsSqR B 0 ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 * det2m)
    (hpref : det2m ≤ (|(basis.det : ℝ)|) ^ ((2 : ℝ) / (k : ℝ)))
    (hdet_le : det2m ≤ (65 : ℝ) * (2 : ℝ) ^ 66) :
    (∀ c (hc : c < k), -(2 ^ 63 : Int) ≤ B ⟨0, hk1⟩ ⟨c, hc⟩ ∧ B ⟨0, hk1⟩ ⟨c, hc⟩ < 2 ^ 63) ∧
    HermiteShortVector GAMMA_NUM GAMMA_DEN basis (B ⟨0, hk1⟩) := by
  have hsq_eq := gsSqQ_zero_eq_squaredNorm hk1 hdet
  have hgam_le : ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 ≤ 9 := by unfold GAMMA_NUM GAMMA_DEN; norm_num
  have hdet_nn : 0 ≤ det2m := by
    by_contra hlt
    have hneg : ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 * det2m < 0 :=
      mul_neg_of_pos_of_neg (by unfold GAMMA_NUM GAMMA_DEN; positivity) (not_le.mp hlt)
    linarith only [hgs0, gsSqR_pos hdet 0, hneg]
  have hsq_lt : (squaredNorm (B ⟨0, hk1⟩) : ℝ) < ((2 : ℝ) ^ 62) ^ 2 := by
    rw [← hsq_eq]
    calc gsSqR B 0 ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 * det2m := hgs0
      _ ≤ 9 * ((65 : ℝ) * (2 : ℝ) ^ 66) := mul_le_mul hgam_le hdet_le hdet_nn (by norm_num)
      _ < (2 : ℝ) ^ 10 * (2 : ℝ) ^ 66 := by
          have : (9 : ℝ) * 65 < (2 : ℝ) ^ 10 := by norm_num
          linarith [mul_lt_mul_of_pos_right this (by positivity : (0 : ℝ) < (2 : ℝ) ^ 66)]
      _ = (2 : ℝ) ^ 76 := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ 124 := pow_le_pow_right₀ (by norm_num) (by decide)
      _ = ((2 : ℝ) ^ 62) ^ 2 := by rw [← pow_mul]
  have hint64 : ∀ c (hc : c < k), -(2 ^ 63 : Int) ≤ B ⟨0, hk1⟩ ⟨c, hc⟩ ∧ B ⟨0, hk1⟩ ⟨c, hc⟩ < 2 ^ 63 := fun c hc => by
    have hterm : (B ⟨0, hk1⟩ ⟨c, hc⟩ : Int) ^ 2 ≤ squaredNorm (B ⟨0, hk1⟩) := by
      unfold squaredNorm
      exact Finset.single_le_sum (fun i _ => sq_nonneg (B ⟨0, hk1⟩ i)) (Finset.mem_univ (⟨c, hc⟩ : Fin k))
    have hsqZ : (B ⟨0, hk1⟩ ⟨c, hc⟩ : Int) ^ 2 < ((2 : Int) ^ 62) ^ 2 := by
      have h1 : ((B ⟨0, hk1⟩ ⟨c, hc⟩ : Int) ^ 2 : ℝ) < ((2 : ℝ) ^ 62) ^ 2 :=
        lt_of_le_of_lt (by exact_mod_cast hterm) hsq_lt
      exact_mod_cast h1
    have habs : |B ⟨0, hk1⟩ ⟨c, hc⟩| < (2 : Int) ^ 62 := by nlinarith [sq_abs (B ⟨0, hk1⟩ ⟨c, hc⟩)]
    have hab := abs_lt.mp habs
    have h62 : (2 : Int) ^ 62 < (2 : Int) ^ 63 := pow_lt_pow_right₀ (by decide) (by decide)
    omega
  have hnz : B ⟨0, hk1⟩ ≠ 0 := fun h0 =>
    hdet (Matrix.det_eq_zero_of_row_eq_zero ⟨0, hk1⟩ fun c => congrFun h0 c)
  have hbd : HermiteLengthBound GAMMA_NUM GAMMA_DEN basis (B ⟨0, hk1⟩) := by
    unfold HermiteLengthBound
    rw [← hsq_eq]
    have hgam_nn : (0 : ℝ) ≤ (GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) := by unfold GAMMA_NUM GAMMA_DEN; positivity
    have hdetB_nn : (0 : ℝ) ≤ (|(basis.det : ℝ)|) := abs_nonneg _
    have hle : gsSqR B 0 ≤ (((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) * (|(basis.det : ℝ)|) ^ ((k : ℝ)⁻¹)) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (|(basis.det : ℝ)| ^ (k : ℝ)⁻¹) 2, ← Real.rpow_mul hdetB_nn,
          show (k : ℝ)⁻¹ * (2 : Nat) = (2 : ℝ) / (k : ℝ) by push_cast; ring]
      exact hgs0.trans (mul_le_mul_of_nonneg_left hpref (sq_nonneg _))
    have hsqrt := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (mul_nonneg hgam_nn (Real.rpow_nonneg hdetB_nn _))] at hsqrt
  exact ⟨hint64, hnz, inLattice_of_sameRowLat_row hlat ⟨0, hk1⟩, hbd⟩

private theorem lll_lower_bounds_of_chol {k m j : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk65 : k ≤ 65) (hmk : m ≤ k) (hj1 : 1 ≤ j) (hjm : j < m)
    (hchol : FPCholeskyInvTight B MU D m 384 0 (136 / 100) (fun _ => 1)) :
    let L_lo_sq : ℚ := max ((1 : ℚ) / (2 : ℚ) ^ 29) (gsSqQ B (j - 1) (by omega) / (136 / 100 : ℚ) ^ (m - j))
    (1 : ℚ) / (2 : ℚ) ^ 29 ≤ L_lo_sq ∧
    (∀ v, InBlockSpan B j m v → L_lo_sq ≤ gsSqProjQ B j (by omega) v) ∧
    gsSqQ B (j - 1) (by omega) * 1 ≤ (136 / 100 : ℚ) * L_lo_sq * (2 : ℚ) ^ 28 := by
  intro L_lo_sq
  have hlov : ∀ r (hr : r + 1 < m), gsSqQ B r (by omega) ≤ (136 / 100 : ℚ) * gsSqQ B (r + 1) (by omega) := fun r hr => by
    have h := hchol.hlov r hr; simp only [gsSqS_zero, mul_one] at h; exact h
  have hchain : ∀ a b (hab : a ≤ b) (hbm : b < m),
      gsSqQ B a (by omega) ≤ (136 / 100 : ℚ) ^ (b - a) * gsSqQ B b (by omega) := by
    intro a b hab hbm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp only [Nat.add_zero, Nat.sub_self, pow_zero, one_mul, le_refl]
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hlov (a + d) (by omega)
      have hgs_eq : gsSqQ B (a + (d + 1)) (by omega) = gsSqQ B (a + d + 1) (by omega) := by congr 1
      rw [show a + (d + 1) - a = (a + d - a) + 1 by omega, pow_succ, hgs_eq]
      calc gsSqQ B a (by omega) ≤ (136 / 100 : ℚ) ^ (a + d - a) * gsSqQ B (a + d) (by omega) := h1
        _ ≤ (136 / 100 : ℚ) ^ (a + d - a) * ((136 / 100 : ℚ) * gsSqQ B (a + d + 1) (by omega)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (136 / 100 : ℚ) ^ (a + d - a) * (136 / 100 : ℚ) * gsSqQ B (a + d + 1) (by omega) := by ring
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · intro v hv
    obtain ⟨c, hc0, ⟨j0, hj0_lo, _, hcj0⟩, hsum⟩ := hv
    obtain ⟨umax, hr1, hum2, hum3⟩ := exists_max_nz_ge ⟨j0, hj0_lo, hcj0⟩
    have hr2 : umax.val < m := by by_contra hge; exact hum2 (hc0 umax (by omega))
    have hge_r := gsSqProjQ_ge_gsSqQ_max hchol.hdet (by omega) hsum hr1 hum2 hum3
    set r := umax.val
    have h1 : (1 : ℚ) / (2 : ℚ) ^ 29 ≤ gsSqQ B r (by omega) := by
      have h0 := gsSqQ_zero_ge_one (by omega : 1 ≤ k) hchol.hdet
      have hc := hchain 0 r (Nat.zero_le r) hr2
      rw [Nat.sub_zero] at hc
      have hpow : (136 / 100 : ℚ) ^ r ≤ (2 : ℚ) ^ 29 :=
        (pow_le_pow_right₀ (by norm_num) (by omega : r ≤ 64)).trans step0_siegel_pow_64_le
      have hmul : (1 : ℚ) ≤ (2 : ℚ) ^ 29 * gsSqQ B r (by omega) :=
        h0.trans (hc.trans (mul_le_mul_of_nonneg_right hpow (bStar_props B hchol.hdet r (by omega)).2.1.le))
      rw [div_le_iff₀ (by positivity)]; linarith only [hmul]
    have h2 : gsSqQ B (j - 1) (by omega) / (136 / 100 : ℚ) ^ (m - j) ≤ gsSqQ B r (by omega) := by
      have hc := hchain (j - 1) r (by omega) hr2
      have hpow : (136 / 100 : ℚ) ^ (r - (j - 1)) ≤ (136 / 100 : ℚ) ^ (m - j) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hmul : gsSqQ B (j - 1) (by omega) ≤ (136 / 100 : ℚ) ^ (m - j) * gsSqQ B r (by omega) :=
        hc.trans (mul_le_mul_of_nonneg_right hpow (bStar_props B hchol.hdet r (by omega)).2.1.le)
      rw [div_le_iff₀ (by positivity)]; linarith only [hmul]
    exact (max_le h1 h2).trans hge_r
  · have hpow63 : (136 / 100 : ℚ) ^ (m - j - 1) ≤ (2 : ℚ) ^ 28 :=
      (pow_le_pow_right₀ (by norm_num) (by omega : m - j - 1 ≤ 63)).trans step0_siegel_pow_63_le
    have hge_div : gsSqQ B (j - 1) (by omega) / (136 / 100 : ℚ) ^ (m - j) ≤ L_lo_sq := le_max_right _ _
    have hmul : gsSqQ B (j - 1) (by omega) ≤ (136 / 100 : ℚ) ^ (m - j) * L_lo_sq := by
      have h := (div_le_iff₀ (by positivity : (0 : ℚ) < (136 / 100 : ℚ) ^ (m - j))).mp hge_div
      linarith only [h]
    have hsplit : (136 / 100 : ℚ) ^ (m - j) = (136 / 100 : ℚ) * (136 / 100 : ℚ) ^ (m - j - 1) := by
      conv_lhs => rw [show m - j = (m - j - 1) + 1 by omega, pow_succ']
    have hL_nn : (0 : ℚ) ≤ L_lo_sq := (by positivity : (0 : ℚ) ≤ 1 / (2 : ℚ) ^ 29).trans (le_max_left _ _)
    rw [mul_one]
    calc gsSqQ B (j - 1) (by omega) ≤ (136 / 100 : ℚ) * (136 / 100 : ℚ) ^ (m - j - 1) * L_lo_sq := by
          rw [← hsplit]; exact hmul
      _ = (136 / 100 : ℚ) * L_lo_sq * (136 / 100 : ℚ) ^ (m - j - 1) := by ring
      _ ≤ (136 / 100 : ℚ) * L_lo_sq * (2 : ℚ) ^ 28 :=
          mul_le_mul_of_nonneg_left hpow63 (by positivity)

private theorem gsSq_of_primal_blockStep {k a q : Nat} {B0 Bf : Fin k → Fin k → Int} {H : ℝ}
    (hq2 : 2 ≤ q) (haq : a + q ≤ k)
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdetf : (Matrix.of Bf).det ≠ 0)
    (hH_pos : 0 < H) (hblk : SameRowBlock a q B0 Bf)
    (hstep : BlockStep H (q - 1) a (a + 1) a (a + q) (rowToCol B0) (rowToCol Bf)) :
    gsSqR Bf a ≤ H ^ 2 * (∏ r ∈ Finset.range q, gsSqR Bf (a + r)) ^ ((1 : ℝ) / (q : ℝ)) := by
  have hR0 : (rowToCol B0).det ≠ 0 := by unfold rowToCol; rw [Matrix.det_transpose]; exact hdet0
  have hRf : (rowToCol Bf).det ≠ 0 := by unfold rowToCol; rw [Matrix.det_transpose]; exact hdetf
  have hgain := hstep.dev_gain (by omega : q - 1 + 1 + a ≤ k) (by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq1 : ((q - 1 : Nat) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast (by omega : q - 1 + 1 = q)
    rw [hq1]; push_cast; field_simp [hq_pos.ne']; ring)
  obtain ⟨U, hU, hEq⟩ := hblk.exists_blockUnimodular hR0
  have hvol_a : logVol (rowToCol Bf) a = logVol (rowToCol B0) a := by
    unfold logVol; rw [hEq, hU.vol_eq_of_le (rowToCol B0) le_rfl]
  have hvol_aq : logVol (rowToCol Bf) (a + q) = logVol (rowToCol B0) (a + q) := by
    unfold logVol; rw [hEq, hU.vol_eq_of_ge (rowToCol B0) le_rfl]
  have hvol_k : logVol (rowToCol Bf) k = logVol (rowToCol B0) k := by
    unfold logVol; rw [hEq, hU.vol_eq_of_ge (rowToCol B0) haq]
  have hda : dev (rowToCol Bf) a = dev (rowToCol B0) a := by unfold dev; rw [hvol_a, hvol_k]
  have hdaq : dev (rowToCol Bf) (a + q) = dev (rowToCol B0) (a + q) := by unfold dev; rw [hvol_aq, hvol_k]
  have hlv1 : logVol (rowToCol Bf) (a + 1) - logVol (rowToCol Bf) a = Real.log (gsSqR Bf a) := by
    rw [logVol_sub_eq_log_prod_gsSq hRf a 1, Finset.prod_range_one, Nat.add_zero,
        gsSq_rowToCol_eq_gsSqQ Bf hdetf (by omega)]
    unfold gsSqR; rw [dite_eq_left (by omega)]
  have hlvq : logVol (rowToCol Bf) (a + q) - logVol (rowToCol Bf) a =
      Real.log (∏ r ∈ Finset.range q, gsSqR Bf (a + r)) := by
    rw [logVol_sub_eq_log_prod_gsSq hRf a q]
    congr 1; refine Finset.prod_congr rfl fun r hr => ?_
    rw [gsSq_rowToCol_eq_gsSqQ Bf hdetf (by have := Finset.mem_range.mp hr; omega)]
    unfold gsSqR; rw [dite_eq_left (by have := Finset.mem_range.mp hr; omega)]
  have hq1 : ((q - 1 : Nat) : ℝ) + 1 = (q : ℝ) := by exact_mod_cast (by omega : q - 1 + 1 = q)
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [← hda, ← hdaq, hq1] at hgain
  have hlog_ineq : Real.log (gsSqR Bf a) ≤
      2 * Real.log H + (1 / (q : ℝ)) * Real.log (∏ r ∈ Finset.range q, gsSqR Bf (a + r)) := by
    have hd1 : dev (rowToCol Bf) (a + 1) - dev (rowToCol Bf) a =
        Real.log (gsSqR Bf a) - (1 / (k : ℝ)) * logVol (rowToCol Bf) k := by
      unfold dev; rw [← hlv1]; push_cast; ring
    have hdq : dev (rowToCol Bf) (a + q) - dev (rowToCol Bf) a =
        Real.log (∏ r ∈ Finset.range q, gsSqR Bf (a + r)) - ((q : ℝ) / (k : ℝ)) * logVol (rowToCol Bf) k := by
      unfold dev; rw [← hlvq]; push_cast; ring
    have h1 : dev (rowToCol Bf) (a + 1) - dev (rowToCol Bf) a ≤
        2 * Real.log H + (dev (rowToCol Bf) (a + q) - dev (rowToCol Bf) a) / (q : ℝ) := by linarith only [hgain]
    rw [hd1, hdq] at h1
    have hdiv : (Real.log (∏ r ∈ Finset.range q, gsSqR Bf (a + r)) - (q : ℝ) / (k : ℝ) * logVol (rowToCol Bf) k) / (q : ℝ) =
        (1 / (q : ℝ)) * Real.log (∏ r ∈ Finset.range q, gsSqR Bf (a + r)) - (1 / (k : ℝ)) * logVol (rowToCol Bf) k := by
      field_simp [hq_ne]
    rw [hdiv] at h1; linarith only [h1]
  have hprod_pos : 0 < ∏ r ∈ Finset.range q, gsSqR Bf (a + r) :=
    Finset.prod_pos fun r _ => gsSqR_pos hdetf (a + r)
  have hexp := Real.exp_le_exp.mpr hlog_ineq
  rw [Real.exp_log (gsSqR_pos hdetf a), Real.exp_add,
      show 2 * Real.log H = Real.log (H ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (sq_pos_of_pos hH_pos),
      show (1 / (q : ℝ)) * Real.log (∏ r ∈ Finset.range q, gsSqR Bf (a + r)) =
        Real.log (∏ r ∈ Finset.range q, gsSqR Bf (a + r)) * (1 / (q : ℝ)) by ring,
      ← Real.rpow_def_of_pos hprod_pos] at hexp
  exact hexp

private theorem bmax_cap_from_uvec28 {k m j : Nat} {B : Fin k → Fin k → Int}
    (hm40 : 40 ≤ m) (hm65 : m ≤ 65) (hmk : m ≤ k) (hjm : j < m) (hge29 : 29 ≤ m - j)
    (hdet : (Matrix.of B).det ≠ 0)
    (hsub : ∀ v : Nat, evalPrunedDBKZ 28 4 LOG_A_136_UB LOG_H28_UB (m - j) = some v →
      subHalfDev B j (m - j) 1 ≤ (v : ℝ) / (SCALE : ℝ))
    (hno : 0 < j → (∏ i ∈ Finset.range m, gsSqR B i) ^ j ≤
      ((10001 : ℝ) / 10000) ^ (2 * m * j) * (∏ i ∈ Finset.range j, gsSqR B i) ^ m) :
    (gsSqQ B j (by omega) : ℝ) ≤ bCap m ((∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ))) := by
  set n := m - j
  set det2m := (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ))
  obtain ⟨v, hev, hv_le⟩ := cert_step0_bmax_sub hm40 hm65 hge29 (by omega : n ≤ m)
  have hdev := hsub v hev
  have hS : (0 : ℝ) < (SCALE : ℝ) := by unfold SCALE; positivity
  have hgs_j : gsSqR B j = (gsSqQ B j (by omega) : ℝ) := by unfold gsSqR; rw [dite_eq_left (by omega)]
  have hgs_pos : ∀ i < m, 0 < gsSqR B i := fun i _ => gsSqR_pos hdet i
  have hprod_suf_pos : 0 < ∏ r ∈ Finset.range n, gsSqR B (j + r) :=
    Finset.prod_pos fun r hr => hgs_pos (j + r) (by have := Finset.mem_range.mp hr; omega)
  have hprod_full_pos : 0 < ∏ i ∈ Finset.range m, gsSqR B i :=
    Finset.prod_pos fun i hi => hgs_pos i (Finset.mem_range.mp hi)
  have hdet2m_pos : 0 < det2m := Real.rpow_pos_of_pos hprod_full_pos _
  have hsuf_eq : subHalfDev B j n 1 =
      (1 / 2 : ℝ) * (Real.log (gsSqR B j) - (1 / (n : ℝ)) * Real.log (∏ r ∈ Finset.range n, gsSqR B (j + r))) := by
    unfold subHalfDev
    rw [Finset.sum_range_one, Nat.add_zero, Nat.cast_one, gsSq_rowToCol_eq_gsSqQ B hdet (by omega : j < k), ← hgs_j]
    have hsum : ∑ i ∈ Finset.range n, Real.log (gsSq (rowToCol B) (j + i)) =
        Real.log (∏ r ∈ Finset.range n, gsSqR B (j + r)) := by
      rw [Real.log_prod (fun r hr => (hgs_pos (j + r) (by have := Finset.mem_range.mp hr; omega)).ne')]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : j + r < k := by have := Finset.mem_range.mp hr; omega
      rw [gsSq_rowToCol_eq_gsSqQ B hdet hrk]; unfold gsSqR; rw [dite_eq_left hrk]
    rw [hsum]
  have hgs_le_suf : gsSqR B j ≤ Real.exp (2 * (v : ℝ) / (SCALE : ℝ)) *
      (∏ r ∈ Finset.range n, gsSqR B (j + r)) ^ ((1 : ℝ) / (n : ℝ)) := by
    have hexp := Real.exp_le_exp.mpr (show Real.log (gsSqR B j) - (1 / (n : ℝ)) * Real.log (∏ r ∈ Finset.range n, gsSqR B (j + r)) ≤
      2 * (v : ℝ) / (SCALE : ℝ) by rw [hsuf_eq] at hdev; rw [mul_div_assoc]; linarith only [hdev])
    rw [Real.exp_sub, Real.exp_log (hgs_pos j hjm),
        show (1 / (n : ℝ)) * Real.log (∏ r ∈ Finset.range n, gsSqR B (j + r)) =
          Real.log (∏ r ∈ Finset.range n, gsSqR B (j + r)) * (1 / (n : ℝ)) by ring,
        ← Real.rpow_def_of_pos hprod_suf_pos, div_le_iff₀ (Real.rpow_pos_of_pos hprod_suf_pos _)] at hexp
    exact hexp
  rw [← hgs_j]; unfold bCap
  by_cases hj0 : j = 0
  · subst hj0
    have hnm : n = m := by omega
    simp only [hnm, ↓reduceIte, Nat.add_zero] at hv_le
    have hprod_eq : (∏ r ∈ Finset.range n, gsSqR B (0 + r)) ^ ((1 : ℝ) / (n : ℝ)) = det2m := by
      dsimp only [det2m]; rw [hnm]; congr 1; exact Finset.prod_congr rfl fun r _ => by rw [Nat.zero_add]
    rw [hprod_eq] at hgs_le_suf
    have hle_exp : 2 * (v : ℝ) / (SCALE : ℝ) ≤ 2 * (bmaxLogBound m : ℝ) / (SCALE : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (Nat.mul_le_mul_left 2 hv_le)) hS.le
    exact hgs_le_suf.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hle_exp) hdet2m_pos.le)
  · have hne : n ≠ m := by omega
    rw [if_neg hne] at hv_le
    have hsuf_le := suffix_det2m_of_no_drop_ineq (by omega) hjm hgs_pos (hno (by omega))
    have hratio : (2 * j : ℝ) / (n : ℝ) ≤ 4 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      rw [div_le_iff₀ hn_pos]
      have hnat : 2 * j ≤ 4 * n := by omega
      exact_mod_cast hnat
    have hslack_pow : ((10001 : ℝ) / 10000) ^ ((2 * j : ℝ) / (n : ℝ)) ≤
        Real.exp (4 * (LOG_SLACK_UB : ℝ) / (SCALE : ℝ)) := by
      have h1 : ((10001 : ℝ) / 10000) ^ ((2 * j : ℝ) / (n : ℝ)) ≤ ((10001 : ℝ) / 10000) ^ (4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hratio
      have h2 : ((10001 : ℝ) / 10000) ^ (4 : ℝ) = Real.exp (4 * Real.log ((10001 : ℝ) / 10000)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10001 / 10000), mul_comm]
      have h3 : 4 * Real.log ((10001 : ℝ) / 10000) ≤ 4 * (LOG_SLACK_UB : ℝ) / (SCALE : ℝ) := by
        have h := mul_le_mul_of_nonneg_left log_slack_le (by norm_num : (0 : ℝ) ≤ 4)
        rw [← mul_div_assoc] at h; exact h
      exact h1.trans (h2.le.trans (Real.exp_le_exp.mpr h3))
    have hcomb_exp : 2 * (v : ℝ) / (SCALE : ℝ) + 4 * (LOG_SLACK_UB : ℝ) / (SCALE : ℝ) ≤
        2 * (bmaxLogBound m : ℝ) / (SCALE : ℝ) := by
      have hnat : 2 * v + 4 * LOG_SLACK_UB ≤ 2 * bmaxLogBound m := by omega
      have hR : (2 * (v : ℝ) + 4 * (LOG_SLACK_UB : ℝ)) / (SCALE : ℝ) ≤ 2 * (bmaxLogBound m : ℝ) / (SCALE : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hnat) hS.le
      rw [← add_div]; exact hR
    calc gsSqR B j
        ≤ Real.exp (2 * (v : ℝ) / (SCALE : ℝ)) *
            (((10001 : ℝ) / 10000) ^ ((2 * j : ℝ) / (n : ℝ)) * det2m) :=
          hgs_le_suf.trans (mul_le_mul_of_nonneg_left hsuf_le (Real.exp_pos _).le)
      _ ≤ Real.exp (2 * (v : ℝ) / (SCALE : ℝ)) *
            (Real.exp (4 * (LOG_SLACK_UB : ℝ) / (SCALE : ℝ)) * det2m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hslack_pow hdet2m_pos.le) (Real.exp_pos _).le
      _ = Real.exp (2 * (v : ℝ) / (SCALE : ℝ) + 4 * (LOG_SLACK_UB : ℝ) / (SCALE : ℝ)) * det2m := by
          rw [← mul_assoc, ← Real.exp_add]
      _ ≤ Real.exp (2 * (bmaxLogBound m : ℝ) / (SCALE : ℝ)) * det2m :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcomb_exp) hdet2m_pos.le

private theorem bmax_cap_from_s8p28 {k m j : Nat} {B : Fin k → Fin k → Int}
    (hm40 : 40 ≤ m) (hm65 : m ≤ 65) (hmk : m ≤ k) (hjm : j < m)
    (hq2 : 2 ≤ m - j) (hq28 : m - j ≤ 28) (hdet : (Matrix.of B).det ≠ 0)
    (hgs_s8 : gsSqR B j ≤ ((231 : ℝ) / 100) ^ 2 *
      (∏ r ∈ Finset.range (m - j), gsSqR B (j + r)) ^ ((1 : ℝ) / ((m - j : Nat) : ℝ)))
    (hno : (∏ i ∈ Finset.range m, gsSqR B i) ^ j ≤
      ((10001 : ℝ) / 10000) ^ (2 * m * j) * (∏ i ∈ Finset.range j, gsSqR B i) ^ m) :
    (gsSqQ B j (by omega) : ℝ) ≤ bCap m ((∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ))) := by
  set det2m := (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ))
  have hgs_j : gsSqR B j = (gsSqQ B j (by omega) : ℝ) := by unfold gsSqR; rw [dite_eq_left (by omega)]
  have hgs_pos : ∀ i < m, 0 < gsSqR B i := fun i _ => gsSqR_pos hdet i
  have hdet2m_pos : 0 < det2m := Real.rpow_pos_of_pos (Finset.prod_pos fun i hi => hgs_pos i (Finset.mem_range.mp hi)) _
  have hsuf_le := suffix_det2m_of_no_drop_ineq (by omega) hjm hgs_pos hno
  have hratio : (2 * j : ℝ) / ((m - j : Nat) : ℝ) ≤ 64 := by
    have hq_pos : (0 : ℝ) < ((m - j : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < m - j)
    rw [div_le_iff₀ hq_pos]
    have hnat : 2 * j ≤ 64 * (m - j) := by omega
    exact_mod_cast hnat
  have hpow64 : ((10001 : ℝ) / 10000) ^ ((2 * j : ℝ) / ((m - j : Nat) : ℝ)) ≤ ((10001 : ℝ) / 10000) ^ (64 : Nat) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hratio
  have hconst : ((231 : ℝ) / 100) ^ 2 * ((10001 : ℝ) / 10000) ^ (64 : Nat) ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 := by
    have h64 : ((10001 : ℝ) / 10000) ^ (64 : Nat) ≤ 101 / 100 := by
      have h8 : ((10001 : ℝ) / 10000) ^ 8 ≤ 1001 / 1000 := by norm_num
      have h64' : (((10001 : ℝ) / 10000) ^ 8) ^ 8 ≤ ((1001 : ℝ) / 1000) ^ 8 := pow_le_pow_left₀ (by positivity) h8 8
      rw [← pow_mul] at h64'
      exact h64'.trans (by norm_num)
    have h231 : ((231 : ℝ) / 100) ^ 2 * (101 / 100) ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 := by
      unfold GAMMA_NUM GAMMA_DEN; norm_num
    exact (mul_le_mul_of_nonneg_left h64 (by positivity)).trans h231
  have hgam_exp : ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 ≤ Real.exp (2 * (bmaxLogBound m : ℝ) / (SCALE : ℝ)) := by
    rw [show 2 * (bmaxLogBound m : ℝ) / (SCALE : ℝ) =
      (bmaxLogBound m : ℝ) / (SCALE : ℝ) + (bmaxLogBound m : ℝ) / (SCALE : ℝ) by ring,
      Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (by unfold GAMMA_NUM GAMMA_DEN; positivity) (gamma_le_exp_bmax hm40 hm65) 2
  rw [← hgs_j]; unfold bCap
  calc gsSqR B j
      ≤ ((231 : ℝ) / 100) ^ 2 * (((10001 : ℝ) / 10000) ^ ((2 * j : ℝ) / ((m - j : Nat) : ℝ)) * det2m) :=
        hgs_s8.trans (mul_le_mul_of_nonneg_left hsuf_le (by positivity))
    _ = (((231 : ℝ) / 100) ^ 2 * ((10001 : ℝ) / 10000) ^ ((2 * j : ℝ) / ((m - j : Nat) : ℝ))) * det2m := by ring
    _ ≤ (((231 : ℝ) / 100) ^ 2 * ((10001 : ℝ) / 10000) ^ (64 : Nat)) * det2m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow64 (by positivity)) hdet2m_pos.le
    _ ≤ Real.exp (2 * (bmaxLogBound m : ℝ) / (SCALE : ℝ)) * det2m :=
        mul_le_mul_of_nonneg_right (hconst.trans hgam_exp) hdet2m_pos.le

private theorem bmax_cap_from_rem1 {k m j : Nat} {B : Fin k → Fin k → Int}
    (hm40 : 40 ≤ m) (hm65 : m ≤ 65) (hmk : m ≤ k) (hjm : j < m) (hrem1 : m - j = 1)
    (hdet : (Matrix.of B).det ≠ 0)
    (hno : (∏ i ∈ Finset.range m, gsSqR B i) ^ j ≤
      ((10001 : ℝ) / 10000) ^ (2 * m * j) * (∏ i ∈ Finset.range j, gsSqR B i) ^ m) :
    (gsSqQ B j (by omega) : ℝ) ≤ bCap m ((∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ))) := by
  set det2m := (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ))
  have hgs_j : gsSqR B j = (gsSqQ B j (by omega) : ℝ) := by unfold gsSqR; rw [dite_eq_left (by omega)]
  have hgs_pos : ∀ i < m, 0 < gsSqR B i := fun i _ => gsSqR_pos hdet i
  have hdet2m_pos : 0 < det2m := Real.rpow_pos_of_pos (Finset.prod_pos fun i hi => hgs_pos i (Finset.mem_range.mp hi)) _
  have hsuf := suffix_det2m_of_no_drop_ineq (by omega) hjm hgs_pos hno
  rw [hrem1, Finset.prod_range_one, Nat.add_zero, Nat.cast_one, div_one, Real.rpow_one, div_one] at hsuf
  have hpow128 : ((10001 : ℝ) / 10000) ^ (2 * j : ℝ) ≤ ((10001 : ℝ) / 10000) ^ (128 : Nat) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast (by omega : 2 * j ≤ 128))
  have h128 : ((10001 : ℝ) / 10000) ^ (128 : Nat) ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 := by
    have h8 : ((10001 : ℝ) / 10000) ^ 8 ≤ 1001 / 1000 := by norm_num
    have h64 : (((10001 : ℝ) / 10000) ^ 8) ^ 8 ≤ ((1001 : ℝ) / 1000) ^ 8 := pow_le_pow_left₀ (by positivity) h8 8
    have h64' : ((10001 : ℝ) / 10000) ^ 64 ≤ 101 / 100 := by
      rw [← pow_mul] at h64; exact h64.trans (by norm_num)
    have h128' : (((10001 : ℝ) / 10000) ^ 64) ^ 2 ≤ ((101 : ℝ) / 100) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h64' 2
    rw [← pow_mul] at h128'
    exact h128'.trans (by unfold GAMMA_NUM GAMMA_DEN; norm_num)
  have hgam_exp : ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 ≤ Real.exp (2 * (bmaxLogBound m : ℝ) / (SCALE : ℝ)) := by
    rw [show 2 * (bmaxLogBound m : ℝ) / (SCALE : ℝ) =
      (bmaxLogBound m : ℝ) / (SCALE : ℝ) + (bmaxLogBound m : ℝ) / (SCALE : ℝ) by ring,
      Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (by unfold GAMMA_NUM GAMMA_DEN; positivity) (gamma_le_exp_bmax hm40 hm65) 2
  rw [← hgs_j]; unfold bCap
  exact hsuf.trans (mul_le_mul_of_nonneg_right (hpow128.trans (h128.trans hgam_exp)) hdet2m_pos.le)

-- =====================================================================
-- Section 2: `Step0RunCallsDisj` Instantiation
-- =====================================================================

private def Step0OuterInv {k : Nat} (basis : Basis k) (sb m : Nat) (s : State) : Prop :=
  m ≤ k ∧
  ∃ B : Fin k → Fin k → Int,
    Gen.SameRowLat B (basisRows basis) ∧
    (Matrix.of B).det ≠ 0 ∧
    (∀ r (hr : r < k) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B ⟨r, hr⟩ ⟨c, hc⟩) ∧
    (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213) ∧
    (∀ l (hl : l < m), ∀ hlk : l < k, gsSqQ B l hlk ≤ (2 : ℚ) ^ 78) ∧
    (∀ l (hl : l < k), m ≤ l → gsSqQ B l hl ≤ (2 : ℚ) ^ 107) ∧
    (∀ r (hr : r < k), rowSqS B r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
    (∀ r (hr : r < k), ∀ c : Fin k, |(B ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
    (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)) ≤ (|(basis.det : ℝ)|) ^ ((2 : ℝ) / (k : ℝ)) ∧
    (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)) ≤ (65 : ℝ) * (2 : ℝ) ^ 66

private def Step0WinPred {k : Nat} (hk1 : 1 ≤ k) (basis : Basis k) (sb : Nat) (s : State) : Prop :=
  ∃ B : Fin k → Fin k → Int,
    Gen.SameRowLat B (basisRows basis) ∧
    (Matrix.of B).det ≠ 0 ∧
    (∀ c (hc : c < k), getS s (bEntryAddr sb k 0 c) 4 = B ⟨0, hk1⟩ ⟨c, hc⟩) ∧
    (∀ c (hc : c < k), -(2 ^ 63 : Int) ≤ B ⟨0, hk1⟩ ⟨c, hc⟩ ∧ B ⟨0, hk1⟩ ⟨c, hc⟩ < 2 ^ 63) ∧
    HermiteShortVector GAMMA_NUM GAMMA_DEN basis (B ⟨0, hk1⟩)

private def Step0HandoffPred {k : Nat} (basis : Basis k) (sb m : Nat) (s : State) : Prop :=
  m ≤ k ∧
  ∃ B : Fin k → Fin k → Int,
    Gen.SameRowLat B (basisRows basis) ∧
    (Matrix.of B).det ≠ 0 ∧
    (∀ r (hr : r < m) (hrk : r < k) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B ⟨r, hrk⟩ ⟨c, hc⟩) ∧
    (∀ l (hl : l < m), ∀ hlk : l < k, gsSqQ B l hlk ≤ (2 : ℚ) ^ 78) ∧
    (∀ r (hr : r < m), ∀ hrk : r < k, rowSqQ B r hrk ≤ (2 : ℚ) ^ 83) ∧
    (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)) ≤ (65 : ℝ) * (2 : ℝ) ^ 66 ∧
    (let det2m := (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ))
     ∀ j < m, Real.sqrt (gsSqR B j) ≤ Real.exp ((bmaxLogBound m : ℝ) / (SCALE : ℝ)) * Real.sqrt det2m) ∧
    Step0SufProdBound m m B ∧
    (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)) ≤ (|(basis.det : ℝ)|) ^ ((2 : ℝ) / (k : ℝ)) ∧
    FPCholeskyInvTight B (fun a b => getS s (muTriAddr sb a b) 7)
      (fun a => getS s (dEntryAddr sb a) 14) m 384 0 (136 / 100) (fun _ => 1)

private def Step0JInv {k : Nat} (basis : Basis k) (sb m j : Nat) (s : State) : Prop :=
  m ≤ k ∧
  ∃ B : Fin k → Fin k → Int,
    Gen.SameRowLat B (basisRows basis) ∧
    (Matrix.of B).det ≠ 0 ∧
    (∀ r (hr : r < k) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B ⟨r, hr⟩ ⟨c, hc⟩) ∧
    (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213) ∧
    (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 107) ∧
    (∀ B', (Matrix.of B').det ≠ 0 → SameRowBlock 0 m B B' → ∀ hm1 : m - 1 < k, gsSqQ B' (m - 1) hm1 ≤ (2 : ℚ) ^ 78) ∧
    (∀ r (hr : r < k), rowSqS B r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
    (∀ r (hr : r < k), ∀ c : Fin k, |(B ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
    (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)) ≤ (|(basis.det : ℝ)|) ^ ((2 : ℝ) / (k : ℝ)) ∧
    (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)) ≤ (65 : ℝ) * (2 : ℝ) ^ 66 ∧
    (∀ t (ht : t < j) (htk : t < k), (gsSqQ B t htk : ℝ) ≤ bCap m ((∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)))) ∧
    Step0SufProdBound m j B ∧
    (0 < j → FPCholeskyInvTight B (fun a b => getS s (muTriAddr sb a b) 7)
      (fun a => getS s (dEntryAddr sb a) 14) m 384 0 (136 / 100) (fun _ => 1)) ∧
    (0 < j → j < m → (∏ i ∈ Finset.range m, gsSqR B i) ^ j ≤
      ((10001 : ℝ) / 10000) ^ (2 * m * j) * (∏ i ∈ Finset.range j, gsSqR B i) ^ m)

private def Step0JMid {k : Nat} (basis : Basis k) (sb m j : Nat) (s : State) : Prop :=
  m ≤ k ∧
  ∃ B : Fin k → Fin k → Int,
    Gen.SameRowLat B (basisRows basis) ∧
    (Matrix.of B).det ≠ 0 ∧
    (∀ r (hr : r < k) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B ⟨r, hr⟩ ⟨c, hc⟩) ∧
    (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213) ∧
    (∀ l (hl : l < k), m ≤ l → gsSqQ B l hl ≤ (2 : ℚ) ^ 107) ∧
    (∀ B', (Matrix.of B').det ≠ 0 → SameRowBlock 0 m B B' → ∀ hm1 : m - 1 < k, gsSqQ B' (m - 1) hm1 ≤ (2 : ℚ) ^ 78) ∧
    (∀ r (hr : r < k), rowSqS B r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
    (∀ r (hr : r < k), ∀ c : Fin k, |(B ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
    (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)) ≤ (|(basis.det : ℝ)|) ^ ((2 : ℝ) / (k : ℝ)) ∧
    (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)) ≤ (65 : ℝ) * (2 : ℝ) ^ 66 ∧
    (∀ t (ht : t ≤ j) (htk : t < k), (gsSqQ B t htk : ℝ) ≤ bCap m ((∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)))) ∧
    Step0SufProdBound m (j + 1) B

private def Step0JLLL {k : Nat} (basis : Basis k) (sb m j : Nat) (s : State) : Prop :=
  m ≤ k ∧
  ∃ B : Fin k → Fin k → Int,
    Gen.SameRowLat B (basisRows basis) ∧
    (Matrix.of B).det ≠ 0 ∧
    (∀ r (hr : r < k) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B ⟨r, hr⟩ ⟨c, hc⟩) ∧
    (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 213) ∧
    (∀ l (hl : l < k), gsSqQ B l hl ≤ (2 : ℚ) ^ 107) ∧
    (∀ B', (Matrix.of B').det ≠ 0 → SameRowBlock 0 m B B' → ∀ hm1 : m - 1 < k, gsSqQ B' (m - 1) hm1 ≤ (2 : ℚ) ^ 78) ∧
    (∀ r (hr : r < k), rowSqS B r hr 0 ≤ ((2 : ℚ) ^ 110) ^ 2) ∧
    (∀ r (hr : r < k), ∀ c : Fin k, |(B ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
    (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)) ≤ (|(basis.det : ℝ)|) ^ ((2 : ℝ) / (k : ℝ)) ∧
    (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)) ≤ (65 : ℝ) * (2 : ℝ) ^ 66 ∧
    (∀ t (ht : t ≤ j) (htk : t < k), (gsSqQ B t htk : ℝ) ≤ bCap m ((∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)))) ∧
    Step0SufProdBound m (j + 1) B ∧
    FPCholeskyInvTight B (fun a b => getS s (muTriAddr sb a b) 7)
      (fun a => getS s (dEntryAddr sb a) 14) m 384 0 (136 / 100) (fun _ => 1)

private noncomputable def step0_build_calls {regions : MemoryRegions} {image : Image} {R : Step0RunBases}
    {sb k : Nat} {basis : Basis k}
    (hR : R.SlicesOk image) (mem : Step0Mem regions image sb) (hk1 : 1 ≤ k) (hk65 : k ≤ 65) :
    Step0RunCallsDisj regions image R sb k
      (Step0OuterInv basis sb) (Step0WinPred hk1 basis sb) (Step0HandoffPred basis sb) cyStepTight := by
  have hsb := mem.hsb_lt
  have hPB0_mem : ∀ {s1 s2 : State}, s1.mem = s2.mem → ∀ r c, getS s2 (bEntryAddr sb k r c) 4 = getS s1 (bEntryAddr sb k r c) 4 :=
    fun hmem _ _ => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
  have hD_mem : ∀ {s1 s2 : State}, s1.mem = s2.mem → (fun a => getS s2 (dEntryAddr sb a) 14) = fun a => getS s1 (dEntryAddr sb a) 14 :=
    fun hmem => funext fun _ => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
  have hMU_mem : ∀ {s1 s2 : State}, s1.mem = s2.mem → (fun a b => getS s2 (muTriAddr sb a b) 7) = fun a b => getS s1 (muTriAddr sb a b) 7 :=
    fun hmem => funext fun _ => funext fun _ => getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
  have hPB0_stk : ∀ {s1 s2 : State} {lo hi : Nat}, hi ≤ 2048 →
      MemExcept s1 s2 (fun a => InRange a (sb + OFF_S0_STK + lo) (sb + OFF_S0_STK + hi)) →
      ∀ r < k, ∀ c < k, getS s2 (bEntryAddr sb k r c) 4 = getS s1 (bEntryAddr sb k r c) 4 := fun hhi hme r hr c hc => by
    have hmul : r * k + c < 65 * 65 := by
      have := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
    exact getS_congr fun w hw => hme.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0 REGION_AB_BYTES at *; omega)
      (by unfold InRange bEntryAddr Step0.OFF_PB0 OFF_S0_STK; omega)
  refine
    { JInv := Step0JInv basis sb
      JMid := Step0JMid basis sb
      JLLL := Step0JLLL basis sb
      hO_mem := fun m s1 s2 hmem ⟨hmk, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
        ⟨hmk, B, h1, h2, fun r hr c hc => (hPB0_mem hmem r c).trans (h3 r hr c hc), h4, h5, h6, h7, h8, h9, h10⟩
      hO_stk := fun m s1 s2 hme ⟨hmk, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
        ⟨hmk, B, h1, h2, fun r hr c hc => (hPB0_stk (by decide) hme r hr c hc).trans (h3 r hr c hc), h4, h5, h6, h7, h8, h9, h10⟩
      hJ_mem := fun m j s1 s2 hmem ⟨hmk, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h11p, h12, h13⟩ =>
        ⟨hmk, B, h1, h2, fun r hr c hc => (hPB0_mem hmem r c).trans (h3 r hr c hc), h4, h5, h6, h7, h8, h9, h10, h11, h11p,
          fun hj => by rw [hMU_mem hmem, hD_mem hmem]; exact h12 hj, h13⟩
      hM_mem := fun m j s1 s2 hmem ⟨hmk, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h11p⟩ =>
        ⟨hmk, B, h1, h2, fun r hr c hc => (hPB0_mem hmem r c).trans (h3 r hr c hc), h4, h5, h6, h7, h8, h9, h10, h11, h11p⟩
      hL_mem := fun m j s1 s2 hmem ⟨hmk, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h11p, h12⟩ =>
        ⟨hmk, B, h1, h2, fun r hr c hc => (hPB0_mem hmem r c).trans (h3 r hr c hc), h4, h5, h6, h7, h8, h9, h10, h11, h11p,
          by rw [hMU_mem hmem, hD_mem hmem]; exact h12⟩
      hW_mem := fun s1 s2 hmem ⟨B, h1, h2, h3, h4, h5⟩ =>
        ⟨B, h1, h2, fun c hc => (hPB0_mem hmem 0 c).trans (h3 c hc), h4, h5⟩
      hH_mem := fun m s1 s2 hmem ⟨hmk, B, h1, h2, h3, h4, h5, h6, h7, h8, h8p, h9⟩ =>
        ⟨hmk, B, h1, h2, fun r hr hrk c hc => (hPB0_mem hmem r c).trans (h3 r hr hrk c hc), h4, h5, h6, h7, h8, h8p,
          by rw [hMU_mem hmem, hD_mem hmem]; exact h9⟩
      win_m1 := fun s ⟨_, B, hlat, hdet, hBm, _, _, _, _, _, hpref, hdet_le⟩ => by
        have h1 : (∏ i ∈ Finset.range 1, gsSqR B i) ^ ((1 : ℝ) / ((1 : Nat) : ℝ)) = gsSqR B 0 := by
          rw [Finset.prod_range_one, Nat.cast_one, div_one, Real.rpow_one]
        rw [h1] at hpref hdet_le
        have hgs0 : gsSqR B 0 ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 * gsSqR B 0 :=
          le_mul_of_one_le_left (gsSqR_pos hdet 0).le (by unfold GAMMA_NUM GAMMA_DEN; norm_num)
        obtain ⟨hi64, hshort⟩ := hermite_and_int64_of_gsSq0_le hk1 hlat hdet hgs0 hpref hdet_le
        exact ⟨B, hlat, hdet, fun c hc => hBm 0 hk1 c hc, hi64, hshort⟩
      small28 := fun m hm2 hm28 =>
        { q_mem := fun s1 s2 hmem ⟨B, h1, h2, h3, h4, h5⟩ =>
            ⟨B, h1, h2, fun c hc => (hPB0_mem hmem 0 c).trans (h3 c hc), h4, h5⟩
          run := fun s ret hret hpc hra ⟨hx10, hx11, hx12, hx13⟩ ⟨hmk, B0, hlat0, hdet0, hBm0, hgs213, hgs_m, hgs_tail, hrow110, hB156, hpref0, hdet_le0⟩ => by
            set H := Real.sqrt ((2 / Real.pi) * (Real.Gamma ((m : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (m : ℝ)))
            have hH_pos : 0 < H := Real.sqrt_pos.mpr (mul_pos (div_pos (by norm_num) Real.pi_pos)
              (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _))
            have hex : ∀ B : Fin k → Fin k → Int, (Matrix.of B).det ≠ 0 →
                ∃ y : Nat → Int, (∃ t < m, y t ≠ 0) ∧
                  (fpProjQForm B 0 m (by omega) y : ℝ) ≤ gsSq (rowToCol B) 0 ∧
                  (fpProjQForm B 0 m (by omega) y : ℝ) ≤ H ^ 2 * (∏ j ∈ Finset.range m, gsSq (rowToCol B) (0 + j)) ^ ((1 : ℝ) / (m : ℝ)) := fun B hB => by
              obtain ⟨y, hynz, hy1, hy2⟩ := exists_short_primal_blichfeldt (a := 0) (q := m) (by omega) (by omega) hB
              rw [Real.sq_sqrt (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le)
                (Real.rpow_nonneg (Real.Gamma_pos_of_pos (by positivity)).le _))]
              exact ⟨y, hynz, hy1, hy2⟩
            obtain ⟨sf, Bf, r, hpcf, hmf, hcsf, hblk, hdetf_abs, hBmf, _, _, _, _, hstep, _⟩ :=
              step0_s8Primal28_spec (eLast0 := 95) (L_lo_sq := 1) (G := fun _ => 1) (H := H)
                hR.hT.hS8Prim28 hR.hT.hU hR.hT.hbS8Prim mem hk1 hk65 hm2 hm28 (by omega) (by decide)
                (by norm_num) (fun _ _ => rfl) (fun h => absurd h (Nat.lt_irrefl 0))
                (fun h => absurd h (Nat.lt_irrefl 0)) (fun h => absurd h (Nat.lt_irrefl 0))
                (fun B hB hbl => by
                  obtain ⟨r', hr', hle⟩ := gsSqQ_last_le_max_gsSqQ_of_sameRowBlock hdet0 hB (by omega) (by omega) hbl
                  have hle' : gsSqQ B (0 + m - 1) (by omega) ≤ gsSqQ B0 r' (by omega) := by
                    simpa only [show 0 + r' = r' by omega] using hle
                  exact hle'.trans ((hgs_m r' hr' (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by decide : 78 ≤ 95))))
                (fun l hl hout => hgs_tail l hl (by omega))
                hBm0 hgs213 hrow110 hB156
                (Submission.Tower.fpCholeskyInvTight_zero hk65 hdet0 (fun _ => le_rfl) (fun _ _ => le_rfl) (one_le_pow₀ (by norm_num)))
                hH_pos hex hret hpc hra hx10 hx11 hx12 hx13
            have hdetf : (Matrix.of Bf).det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdetf_abs; exact hdet0 (abs_eq_zero.mp hdetf_abs.symm)
            have hprod_eq : ∏ i ∈ Finset.range m, gsSqR Bf i = ∏ i ∈ Finset.range m, gsSqR B0 i := by
              simpa only [Nat.zero_add] using prod_gsSqR_eq_of_sameRowBlock hdet0 (by omega : 0 + m ≤ k) hblk
            have hHeff_pos : 0 < H * Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ))) :=
              mul_pos hH_pos (Real.sqrt_pos.mpr (by norm_num))
            have hgs_s8 := gsSq_of_primal_blockStep hm2 (by omega) hdet0 hdetf hHeff_pos hblk hstep
            have hprod_simp : ∏ r ∈ Finset.range m, gsSqR Bf (0 + r) = ∏ i ∈ Finset.range m, gsSqR Bf i :=
              Finset.prod_congr rfl fun r _ => by rw [Nat.zero_add]
            rw [hprod_simp] at hgs_s8
            have hHeff_le : H * Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ))) ≤ (GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ) :=
              (blichfeldt_eff_le_231 hm2 hm28).trans (by unfold GAMMA_NUM GAMMA_DEN; norm_num)
            have hgs0_le : gsSqR Bf 0 ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 *
                (∏ i ∈ Finset.range m, gsSqR Bf i) ^ ((1 : ℝ) / (m : ℝ)) :=
              hgs_s8.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hHeff_pos.le hHeff_le 2)
                (Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (gsSqR_pos hdetf i).le) _))
            obtain ⟨hi64, hshort⟩ := hermite_and_int64_of_gsSq0_le hk1 (sameRowLat_trans (genSameRowLat_of_fp hblk.sameLat) hlat0) hdetf
              hgs0_le (by rw [hprod_eq]; exact hpref0) (by rw [hprod_eq]; exact hdet_le0)
            have hcy : (if m ≤ 16 then 10 ^ 18 + CY_U16_PRIM + 50 else CY_S8_28_TIGHT) ≤ cyStepTight m := by
              unfold cyStepTight; split_ifs <;> omega
            refine ⟨sf, r.mono hcy hcy, hpcf,
              fun ad had hn => hmf.rdW_eq had (fun hm' => hn (step0_s8WorkMod_mono (by decide) hm')),
              hcsf, Bf, sameRowLat_trans (genSameRowLat_of_fp hblk.sameLat) hlat0, hdetf, fun c hc => hBmf 0 hk1 c hc, hi64, hshort⟩ }
      small39 := fun m hm29 hm39 =>
        { q_mem := fun s1 s2 hmem ⟨B, h1, h2, h3, h4, h5⟩ =>
            ⟨B, h1, h2, fun c hc => (hPB0_mem hmem 0 c).trans (h3 c hc), h4, h5⟩
          run := fun s ret hret hpc hra ⟨hx10, hx11, hx12, hx13, hx14⟩ ⟨hmk, B0, hlat0, hdet0, hBm0, hgs213, hgs_m, hgs_tail, hrow110, hB156, hpref0, hdet_le0⟩ => by
            obtain ⟨sf, Bf, r, hpcf, hmf, hcsf, hblk, hdetf_abs, hBmf, _, _, _, _, _, hsub⟩ :=
              step0_uvec28Primal_spec (L_lo_sq := 1) (G := fun _ => 1)
                hR.hUVec28 hR.hT hR.hbUVec28 mem hk1 hk65 hm29 (by omega) (by decide)
                (one_le_pow₀ (by norm_num)) (fun _ _ => rfl) (fun h => absurd h (Nat.lt_irrefl 0))
                (fun h => absurd h (Nat.lt_irrefl 0)) (fun h => absurd h (Nat.lt_irrefl 0))
                (fun B hB hbl => by
                  obtain ⟨r', hr', hle⟩ := gsSqQ_last_le_max_gsSqQ_of_sameRowBlock hdet0 hB (by omega) (by omega) hbl
                  have hle' : gsSqQ B (0 + m - 1) (by omega) ≤ gsSqQ B0 r' (by omega) := by
                    simpa only [show 0 + r' = r' by omega] using hle
                  exact hle'.trans (hgs_m r' hr' (by omega)))
                (fun l hl hout => hgs_tail l hl (by omega))
                hBm0 hgs213 hrow110 hB156
                (Submission.Tower.fpCholeskyInvTight_zero hk65 hdet0 (fun _ => le_rfl) (fun _ _ => le_rfl) (one_le_pow₀ (by norm_num)))
                hret hpc hra hx10 hx11 hx12 hx13 hx14
            have hdetf : (Matrix.of Bf).det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdetf_abs; exact hdet0 (abs_eq_zero.mp hdetf_abs.symm)
            have hprod_eq : ∏ i ∈ Finset.range m, gsSqR Bf i = ∏ i ∈ Finset.range m, gsSqR B0 i := by
              simpa only [Nat.zero_add] using prod_gsSqR_eq_of_sameRowBlock hdet0 (by omega : 0 + m ≤ k) hblk
            have hgam_exp := uvec_small_k_gamma_le hm29 hm39 hsub
            have hprod_pos : 0 < ∏ i ∈ Finset.range m, gsSqR Bf i :=
              Finset.prod_pos fun i _ => gsSqR_pos hdetf i
            have hsub_eq : subHalfDev Bf 0 m 1 =
                (1 / 2 : ℝ) * (Real.log (gsSqR Bf 0) - (1 / (m : ℝ)) * Real.log (∏ i ∈ Finset.range m, gsSqR Bf i)) := by
              unfold subHalfDev
              rw [Finset.sum_range_one, Nat.add_zero, Nat.cast_one, gsSq_rowToCol_eq_gsSqQ Bf hdetf hk1]
              have hg0 : (gsSqQ Bf 0 hk1 : ℝ) = gsSqR Bf 0 := by unfold gsSqR; rw [dite_eq_left (by omega : 0 < k)]
              have hsum : ∑ i ∈ Finset.range m, Real.log (gsSq (rowToCol Bf) (0 + i)) =
                  Real.log (∏ i ∈ Finset.range m, gsSqR Bf i) := by
                rw [Real.log_prod (fun i _ => (gsSqR_pos hdetf i).ne')]
                refine Finset.sum_congr rfl fun i hi => ?_
                have hik : i < k := by have := Finset.mem_range.mp hi; omega
                rw [Nat.zero_add, gsSq_rowToCol_eq_gsSqQ Bf hdetf hik]; unfold gsSqR; rw [dite_eq_left hik]
              rw [hg0, hsum]
            have hgs0_le : gsSqR Bf 0 ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 *
                (∏ i ∈ Finset.range m, gsSqR Bf i) ^ ((1 : ℝ) / (m : ℝ)) := by
              have hsq := pow_le_pow_left₀ (Real.exp_pos _).le hgam_exp 2
              rw [← Real.exp_nat_mul, Nat.cast_ofNat, hsub_eq,
                  show (2 : ℝ) * ((1 / 2 : ℝ) * (Real.log (gsSqR Bf 0) - (1 / (m : ℝ)) * Real.log (∏ i ∈ Finset.range m, gsSqR Bf i))) =
                    Real.log (gsSqR Bf 0) - (1 / (m : ℝ)) * Real.log (∏ i ∈ Finset.range m, gsSqR Bf i) by ring,
                  Real.exp_sub, Real.exp_log (gsSqR_pos hdetf 0),
                  show (1 / (m : ℝ)) * Real.log (∏ i ∈ Finset.range m, gsSqR Bf i) =
                    Real.log (∏ i ∈ Finset.range m, gsSqR Bf i) * (1 / (m : ℝ)) by ring,
                  ← Real.rpow_def_of_pos hprod_pos, div_le_iff₀ (Real.rpow_pos_of_pos hprod_pos _)] at hsq
              exact hsq
            obtain ⟨hi64, hshort⟩ := hermite_and_int64_of_gsSq0_le hk1 (sameRowLat_trans (genSameRowLat_of_fp hblk.sameLat) hlat0) hdetf
              hgs0_le (by rw [hprod_eq]; exact hpref0) (by rw [hprod_eq]; exact hdet_le0)
            have hcy : cyUVec28 m 2 ≤ cyStepTight m := by
              unfold cyStepTight cyUVec28; rw [if_neg (by omega), if_neg (by omega)]; omega
            exact ⟨sf, r.mono hcy hcy, hpcf, hmf, hcsf, Bf, sameRowLat_trans (genSameRowLat_of_fp hblk.sameLat) hlat0, hdetf,
              fun c hc => hBmf 0 hk1 c hc, hi64, hshort⟩ }
      j_start := fun m hm40 hmk s ⟨_, B0, hlat0, hdet0, hBm0, hgs213, hgs_m, hgs_tail, hrow110, hB156, hpref0, hdet_le0⟩ =>
        ⟨hmk, B0, hlat0, hdet0, hBm0, hgs213,
          fun l hl => if hlm : l < m then (hgs_m l hlm hl).trans (pow_le_pow_right₀ (by norm_num) (by decide : 78 ≤ 107)) else hgs_tail l hl (by omega),
          fun B' hB' hblk hm1 => by
            obtain ⟨r', hr', hle⟩ := gsSqQ_last_le_max_gsSqQ_of_sameRowBlock hdet0 hB' (by omega) (by omega) hblk
            have hle' : gsSqQ B' (m - 1) hm1 ≤ gsSqQ B0 r' (by omega) := by simpa only [Nat.zero_add] using hle
            exact hle'.trans (hgs_m r' hr' (by omega)),
          hrow110, hB156, hpref0, hdet_le0, fun _ ht _ => absurd ht (Nat.not_lt_zero _),
          fun _ _ => by simp only [Finset.range_zero, Finset.prod_empty, le_refl],
          fun h0 => absurd h0 (Nat.lt_irrefl 0), fun h0 _ => absurd h0 (Nat.lt_irrefl 0)⟩
      j_uvec28 := fun m j hm40 hmk hjm hge29 =>
        { q_mem := fun s1 s2 hmem ⟨hmk', B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h11p⟩ =>
            ⟨hmk', B, h1, h2, fun r hr c hc => (hPB0_mem hmem r c).trans (h3 r hr c hc), h4, h5, h6, h7, h8, h9, h10, h11, h11p⟩
          run := fun s ret hret hpc hra ⟨hx10, hx11, hx12, hx13, hx14⟩ ⟨_, B0, hlat0, hdet0, hBm0, hgs213, hgs107, hlast78, hrow110, hB156, hpref0, hdet_le0, hcap0, hprod0, hchol_fn, hno0⟩ => by
            let G : Nat → ℚ := fun r => if r < j then 1 else (2 : ℚ) ^ 28
            let L_lo_sq : ℚ := if hj : 0 < j then max ((1 : ℚ) / (2 : ℚ) ^ 29) (gsSqQ B0 (j - 1) (by omega) / (136 / 100 : ℚ) ^ (m - j)) else 1
            have hchol_j : FPCholeskyInvTight B0 (fun i t => getS s (muTriAddr sb i t) 7)
                (fun i => getS s (dEntryAddr sb i) 14) j 384 0 (136 / 100) G := by
              by_cases hj0 : j = 0
              · subst hj0
                exact Submission.Tower.fpCholeskyInvTight_zero hk65 hdet0
                  (fun r => by dsimp only [G]; split_ifs <;> norm_num)
                  (fun r _ => by dsimp only [G]; rw [if_neg (Nat.not_lt_zero r), if_neg (Nat.not_lt_zero k)])
                  (by dsimp only [G]; rw [if_neg (Nat.not_lt_zero _)]; exact pow_le_pow_right₀ (by norm_num) (by decide : 28 ≤ 50))
              · have hc := hchol_fn (by omega)
                exact fpCholeskyInvTight_mono_G (step0_chol_truncate (by omega : j ≤ m) hc)
                  (fun r hr => by dsimp only [G]; rw [if_pos hr])
                  (fun r => by dsimp only [G]; split_ifs <;> norm_num)
                  (fun r _ => by
                    dsimp only [G]
                    rw [show (if k < j then (1 : ℚ) else (2 : ℚ) ^ 28) = (2 : ℚ) ^ 28 from if_neg (by omega)]
                    split_ifs <;> norm_num)
                  (by
                    have h37 : (37 / 10 : ℚ) ^ k ≤ (2 : ℚ) ^ 130 :=
                      (pow_le_pow_left₀ (by norm_num) (by norm_num : (37 / 10 : ℚ) ≤ 4) k).trans
                        ((pow_le_pow_right₀ (by norm_num) hk65).trans (by norm_num))
                    dsimp only [G]; rw [if_neg (by omega)]
                    calc (2 : ℚ) ^ 28 * (37 / 10 : ℚ) ^ k * 10000
                        ≤ (2 : ℚ) ^ 28 * (2 : ℚ) ^ 130 * (2 : ℚ) ^ 14 := by
                          have h1 : (2 : ℚ) ^ 28 * (37 / 10 : ℚ) ^ k ≤ (2 : ℚ) ^ 28 * (2 : ℚ) ^ 130 :=
                            mul_le_mul_of_nonneg_left h37 (by positivity)
                          exact mul_le_mul h1 (by norm_num) (by positivity) (by positivity)
                      _ = (2 : ℚ) ^ 172 := by rw [← pow_add, ← pow_add]
                      _ ≤ (2 : ℚ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide))
            obtain ⟨sf, Bf, r, hpcf, hmf, hcsf, hblk, hdetf_abs, hBmf, hgs213_f, hrow110_f, hB156_f, _, _, hsub⟩ :=
              step0_uvec28Primal_spec (L_lo_sq := L_lo_sq) (G := G)
                hR.hUVec28 hR.hT hR.hbUVec28 mem hk1 hk65 hge29 (by omega) (by decide)
                (by dsimp only [G]; rw [if_neg (by omega)])
                (fun r hr => by dsimp only [G]; rw [if_neg (by omega), if_neg (Nat.lt_irrefl j)])
                (fun hj v hv => by
                  dsimp only [L_lo_sq]; rw [dif_pos hj]
                  exact (lll_lower_bounds_of_chol hk65 hmk hj hjm (hchol_fn hj)).2.1 v (by simpa only [show j + (m - j) = m by omega] using hv))
                (fun hj => by
                  dsimp only [L_lo_sq, G]; rw [dif_pos hj, if_pos (by omega), if_neg (Nat.lt_irrefl j)]
                  exact (lll_lower_bounds_of_chol hk65 hmk hj hjm (hchol_fn hj)).2.2)
                (fun hj => by dsimp only [L_lo_sq]; rw [dif_pos hj]; exact (lll_lower_bounds_of_chol hk65 hmk hj hjm (hchol_fn hj)).1)
                (fun B hB hbl => by
                  have hblk0m := step0_sameRowBlock_of_sub (by omega : 0 ≤ j) (by omega : j + (m - j) ≤ 0 + m) hbl
                  simpa only [show j + (m - j) - 1 = m - 1 by omega] using hlast78 B hB hblk0m (by omega))
                (fun l hl _ => hgs107 l hl)
                hBm0 hgs213 hrow110 hB156 hchol_j hret hpc hra hx10 hx11 hx12 hx13 hx14
            have hdetf : (Matrix.of Bf).det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdetf_abs; exact hdet0 (abs_eq_zero.mp hdetf_abs.symm)
            have hblk0m : SameRowBlock 0 m B0 Bf := step0_sameRowBlock_of_sub (by omega) (by omega) hblk
            have hprod_eq : ∏ i ∈ Finset.range m, gsSqR Bf i = ∏ i ∈ Finset.range m, gsSqR B0 i := by
              simpa only [Nat.zero_add] using prod_gsSqR_eq_of_sameRowBlock hdet0 (by omega : 0 + m ≤ k) hblk0m
            have hpref_prod_eq : ∏ i ∈ Finset.range j, gsSqR Bf i = ∏ i ∈ Finset.range j, gsSqR B0 i :=
              Finset.prod_congr rfl fun i hi => by
                have hij := Finset.mem_range.mp hi
                unfold gsSqR; rw [dite_eq_left (by omega), dite_eq_left (by omega),
                  gsSqQ_eq_of_sameRowBlock_lt hdet0 hdetf hblk hij (by omega)]
            have hcap_f : ∀ t (ht : t ≤ j) (htk : t < k),
                (gsSqQ Bf t htk : ℝ) ≤ bCap m ((∏ i ∈ Finset.range m, gsSqR Bf i) ^ ((1 : ℝ) / (m : ℝ))) := fun t ht htk => by
              by_cases htj : t < j
              · rw [gsSqQ_eq_of_sameRowBlock_lt hdet0 hdetf hblk htj htk, hprod_eq]; exact hcap0 t htj htk
              · have hteq : t = j := by omega
                subst hteq
                exact bmax_cap_from_uvec28 hm40 (by omega) hmk hjm hge29 hdetf hsub
                  (fun hj => by rw [hprod_eq, hpref_prod_eq]; exact hno0 hj hjm)
            have hprod_f : Step0SufProdBound m (j + 1) Bf := by
              refine step0SufProd_extend hjm hmk hdet0 hdetf hblk hprod0 ?_
              obtain ⟨v, hev, hv_exp⟩ := exp_uvec28_le_step0SufR hge29 (by omega)
              have hdev := hsub v hev
              have hgs_pos : ∀ i < m, 0 < gsSqR Bf i := fun i _ => gsSqR_pos hdetf i
              have hps_pos : 0 < ∏ r ∈ Finset.range (m - j), gsSqR Bf (j + r) :=
                Finset.prod_pos fun r hr => hgs_pos (j + r) (by have := Finset.mem_range.mp hr; omega)
              have hgs_j : gsSqR Bf j = (gsSqQ Bf j (by omega) : ℝ) := by unfold gsSqR; rw [dite_eq_left (by omega)]
              have hsuf_eq : subHalfDev Bf j (m - j) 1 =
                  (1 / 2 : ℝ) * (Real.log (gsSqR Bf j) - (1 / ((m - j : Nat) : ℝ)) * Real.log (∏ r ∈ Finset.range (m - j), gsSqR Bf (j + r))) := by
                unfold subHalfDev
                rw [Finset.sum_range_one, Nat.add_zero, Nat.cast_one, gsSq_rowToCol_eq_gsSqQ Bf hdetf (by omega), ← hgs_j]
                rw [Real.log_prod (fun r hr => (hgs_pos (j + r) (by have := Finset.mem_range.mp hr; omega)).ne')]
                congr 2; congr 1; refine Finset.sum_congr rfl fun r hr => ?_
                have hrk : j + r < k := by have := Finset.mem_range.mp hr; omega
                rw [gsSq_rowToCol_eq_gsSqQ Bf hdetf hrk]; unfold gsSqR; rw [dite_eq_left hrk]
              have hgs_le : gsSqR Bf j ≤ Real.exp (2 * (v : ℝ) / (SCALE : ℝ)) *
                  (∏ r ∈ Finset.range (m - j), gsSqR Bf (j + r)) ^ ((1 : ℝ) / ((m - j : Nat) : ℝ)) := by
                have hexp := Real.exp_le_exp.mpr (show Real.log (gsSqR Bf j) - (1 / ((m - j : Nat) : ℝ)) * Real.log (∏ r ∈ Finset.range (m - j), gsSqR Bf (j + r)) ≤
                  2 * (v : ℝ) / (SCALE : ℝ) by rw [hsuf_eq] at hdev; rw [mul_div_assoc]; linarith only [hdev])
                rw [Real.exp_sub, Real.exp_log (hgs_pos j hjm),
                    show (1 / ((m - j : Nat) : ℝ)) * Real.log (∏ r ∈ Finset.range (m - j), gsSqR Bf (j + r)) =
                      Real.log (∏ r ∈ Finset.range (m - j), gsSqR Bf (j + r)) * (1 / ((m - j : Nat) : ℝ)) by ring,
                    ← Real.rpow_def_of_pos hps_pos, div_le_iff₀ (Real.rpow_pos_of_pos hps_pos _)] at hexp
                exact hexp
              have hsq := Real.sqrt_le_sqrt hgs_le
              rw [Real.sqrt_mul (Real.exp_pos _).le,
                  show 2 * (v : ℝ) / (SCALE : ℝ) = (v : ℝ) / (SCALE : ℝ) + (v : ℝ) / (SCALE : ℝ) by ring,
                  Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le] at hsq
              have h10065 := sqrt_suffix_det2m_le_10065 (by omega) hjm hdetf (fun hj => by rw [hprod_eq, hpref_prod_eq]; exact hno0 hj hjm)
              exact hsq.trans ((mul_le_mul hv_exp h10065 (Real.sqrt_nonneg _) (by unfold step0SufR; positivity)).trans (le_of_eq (by ring)))
            have hcy : cyUVec28 (m - j) 4 ≤ cyStepTight (m - j) := by
              unfold cyStepTight; rw [if_neg (by omega), if_neg (by omega)]
            exact ⟨sf, r.mono hcy hcy, hpcf, hmf, hcsf, hmk, Bf, sameRowLat_trans (genSameRowLat_of_fp hblk.sameLat) hlat0, hdetf, hBmf,
              hgs213_f, fun l hl hlm => by rw [gsSqQ_eq_of_sameRowBlock_ge hdet0 (by omega) hblk0m (by omega) hl]; exact hgs107 l hl,
              fun B' hB' hbl' hm1 => hlast78 B' hB' (step0_sameRowBlock_trans hblk0m hbl') hm1,
              hrow110_f, hB156_f, by rw [hprod_eq]; exact hpref0, by rw [hprod_eq]; exact hdet_le0, hcap_f, hprod_f⟩ }
      j_s8p28 := fun m j hm40 hmk hjm hge2 hlt29 =>
        { q_mem := fun s1 s2 hmem ⟨hmk', B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h11p⟩ =>
            ⟨hmk', B, h1, h2, fun r hr c hc => (hPB0_mem hmem r c).trans (h3 r hr c hc), h4, h5, h6, h7, h8, h9, h10, h11, h11p⟩
          run := fun s ret hret hpc hra ⟨hx10, hx11, hx12, hx13⟩ ⟨_, B0, hlat0, hdet0, hBm0, hgs213, hgs107, hlast78, hrow110, hB156, hpref0, hdet_le0, hcap0, hprod0, hchol_fn, hno0⟩ => by
            have hj1 : 1 ≤ j := by omega
            set q := m - j
            let G : Nat → ℚ := fun r => if r < j then 1 else (2 : ℚ) ^ 28
            let L_lo_sq : ℚ := max ((1 : ℚ) / (2 : ℚ) ^ 29) (gsSqQ B0 (j - 1) (by omega) / (136 / 100 : ℚ) ^ q)
            have hchol_j : FPCholeskyInvTight B0 (fun i t => getS s (muTriAddr sb i t) 7)
                (fun i => getS s (dEntryAddr sb i) 14) j 384 0 (136 / 100) G :=
              fpCholeskyInvTight_mono_G (step0_chol_truncate (by omega : j ≤ m) (hchol_fn hj1))
                (fun r hr => by dsimp only [G]; rw [if_pos hr])
                (fun r => by dsimp only [G]; split_ifs <;> norm_num)
                (fun r _ => by
                  dsimp only [G]
                  rw [show (if k < j then (1 : ℚ) else (2 : ℚ) ^ 28) = (2 : ℚ) ^ 28 from if_neg (by omega)]
                  split_ifs <;> norm_num)
                (by
                  have h37 : (37 / 10 : ℚ) ^ k ≤ (2 : ℚ) ^ 130 :=
                    (pow_le_pow_left₀ (by norm_num) (by norm_num : (37 / 10 : ℚ) ≤ 4) k).trans
                      ((pow_le_pow_right₀ (by norm_num) hk65).trans (by norm_num))
                  dsimp only [G]; rw [if_neg (by omega)]
                  calc (2 : ℚ) ^ 28 * (37 / 10 : ℚ) ^ k * 10000
                      ≤ (2 : ℚ) ^ 28 * (2 : ℚ) ^ 130 * (2 : ℚ) ^ 14 := by
                        have h1 : (2 : ℚ) ^ 28 * (37 / 10 : ℚ) ^ k ≤ (2 : ℚ) ^ 28 * (2 : ℚ) ^ 130 :=
                          mul_le_mul_of_nonneg_left h37 (by positivity)
                        exact mul_le_mul h1 (by norm_num) (by positivity) (by positivity)
                    _ = (2 : ℚ) ^ 172 := by rw [← pow_add, ← pow_add]
                    _ ≤ (2 : ℚ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide))
            set H := Real.sqrt ((2 / Real.pi) * (Real.Gamma ((q : ℝ) / 2 + 2)) ^ ((2 : ℝ) / (q : ℝ)))
            have hH_pos : 0 < H := Real.sqrt_pos.mpr (mul_pos (div_pos (by norm_num) Real.pi_pos)
              (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _))
            have hex : ∀ B : Fin k → Fin k → Int, (Matrix.of B).det ≠ 0 →
                ∃ y : Nat → Int, (∃ t < q, y t ≠ 0) ∧
                  (fpProjQForm B j q (by omega) y : ℝ) ≤ gsSq (rowToCol B) j ∧
                  (fpProjQForm B j q (by omega) y : ℝ) ≤ H ^ 2 * (∏ r ∈ Finset.range q, gsSq (rowToCol B) (j + r)) ^ ((1 : ℝ) / (q : ℝ)) := fun B hB => by
              obtain ⟨y, hynz, hy1, hy2⟩ := exists_short_primal_blichfeldt (a := j) (q := q) (by omega) (by omega) hB
              rw [Real.sq_sqrt (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le)
                (Real.rpow_nonneg (Real.Gamma_pos_of_pos (by positivity)).le _))]
              exact ⟨y, hynz, hy1, hy2⟩
            obtain ⟨sf, Bf, r, hpcf, hmf, hcsf, hblk, hdetf_abs, hBmf, hgs213_f, hrow110_f, hB156_f, _, hstep, _⟩ :=
              step0_s8Primal28_spec (eLast0 := 95) (L_lo_sq := L_lo_sq) (G := G) (H := H)
                hR.hT.hS8Prim28 hR.hT.hU hR.hT.hbS8Prim mem hk1 hk65 hge2 (by omega) (by omega) (by decide)
                (by dsimp only [G]; rw [if_neg (by omega)]; exact pow_le_pow_right₀ (by norm_num) (by decide))
                (fun r hr => by dsimp only [G]; rw [if_neg (by omega), if_neg (Nat.lt_irrefl j)])
                (fun _ v hv => (lll_lower_bounds_of_chol hk65 hmk hj1 hjm (hchol_fn hj1)).2.1 v (by simpa only [show j + q = m by omega] using hv))
                (fun _ => by
                  dsimp only [G]; rw [if_pos (by omega), if_neg (Nat.lt_irrefl j)]
                  exact (lll_lower_bounds_of_chol hk65 hmk hj1 hjm (hchol_fn hj1)).2.2)
                (fun _ => (div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide : 29 ≤ 63))).trans
                  (lll_lower_bounds_of_chol hk65 hmk hj1 hjm (hchol_fn hj1)).1)
                (fun B hB hbl => by
                  have hblk0m := step0_sameRowBlock_of_sub (by omega : 0 ≤ j) (by omega : j + q ≤ 0 + m) hbl
                  have hle' : gsSqQ B (j + q - 1) (by omega) ≤ (2 : ℚ) ^ 78 := by
                    simpa only [show j + q - 1 = m - 1 by omega] using hlast78 B hB hblk0m (by omega)
                  exact hle'.trans (pow_le_pow_right₀ (by norm_num) (by decide : 78 ≤ 95)))
                (fun l hl _ => hgs107 l hl)
                hBm0 hgs213 hrow110 hB156 hchol_j hH_pos hex hret hpc hra hx10 hx11 hx12 hx13
            have hdetf : (Matrix.of Bf).det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdetf_abs; exact hdet0 (abs_eq_zero.mp hdetf_abs.symm)
            have hblk0m : SameRowBlock 0 m B0 Bf := step0_sameRowBlock_of_sub (by omega) (by omega) hblk
            have hprod_eq : ∏ i ∈ Finset.range m, gsSqR Bf i = ∏ i ∈ Finset.range m, gsSqR B0 i := by
              simpa only [Nat.zero_add] using prod_gsSqR_eq_of_sameRowBlock hdet0 (by omega : 0 + m ≤ k) hblk0m
            have hpref_prod_eq : ∏ i ∈ Finset.range j, gsSqR Bf i = ∏ i ∈ Finset.range j, gsSqR B0 i :=
              Finset.prod_congr rfl fun i hi => by
                have hij := Finset.mem_range.mp hi
                unfold gsSqR; rw [dite_eq_left (by omega), dite_eq_left (by omega),
                  gsSqQ_eq_of_sameRowBlock_lt hdet0 hdetf hblk hij (by omega)]
            have hHeff_pos : 0 < H * Real.sqrt ((1 + (1 / 1001 : ℝ)) / (1 - (1 / 1001 : ℝ))) :=
              mul_pos hH_pos (Real.sqrt_pos.mpr (by norm_num))
            have hgs_s8 := gsSq_of_primal_blockStep hge2 (by omega) hdet0 hdetf hHeff_pos hblk hstep
            have hgs_231 : gsSqR Bf j ≤ ((231 : ℝ) / 100) ^ 2 *
                (∏ r ∈ Finset.range q, gsSqR Bf (j + r)) ^ ((1 : ℝ) / (q : ℝ)) :=
              hgs_s8.trans (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ hHeff_pos.le (blichfeldt_eff_le_231 hge2 (by omega)) 2)
                (Real.rpow_nonneg (Finset.prod_nonneg fun r _ => (gsSqR_pos hdetf (j + r)).le) _))
            have hcap_f : ∀ t (ht : t ≤ j) (htk : t < k),
                (gsSqQ Bf t htk : ℝ) ≤ bCap m ((∏ i ∈ Finset.range m, gsSqR Bf i) ^ ((1 : ℝ) / (m : ℝ))) := fun t ht htk => by
              by_cases htj : t < j
              · rw [gsSqQ_eq_of_sameRowBlock_lt hdet0 hdetf hblk htj htk, hprod_eq]; exact hcap0 t htj htk
              · have hteq : t = j := by omega
                subst hteq
                exact bmax_cap_from_s8p28 hm40 (by omega) hmk hjm hge2 (by omega) hdetf hgs_231
                  (by rw [hprod_eq, hpref_prod_eq]; exact hno0 hj1 hjm)
            have hprod_f : Step0SufProdBound m (j + 1) Bf := by
              refine step0SufProd_extend hjm hmk hdet0 hdetf hblk hprod0 ?_
              have hsq := Real.sqrt_le_sqrt hgs_s8
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hHeff_pos.le] at hsq
              have hH_le := blichfeldt_eff_le_step0SufR hge2 (by omega)
              have h10065 := sqrt_suffix_det2m_le_10065 (by omega) hjm hdetf (fun hj => by rw [hprod_eq, hpref_prod_eq]; exact hno0 hj hjm)
              exact hsq.trans ((mul_le_mul hH_le h10065 (Real.sqrt_nonneg _) (by unfold step0SufR; positivity)).trans (le_of_eq (by ring)))
            have hcy : (if q ≤ 16 then 10 ^ 18 + CY_U16_PRIM + 50 else CY_S8_28_TIGHT) ≤ cyStepTight q := by
              unfold cyStepTight; split_ifs <;> omega
            exact ⟨sf, r.mono hcy hcy, hpcf,
              fun ad had hn => hmf.rdW_eq had (fun hm' => hn (step0_s8WorkMod_mono (by decide) hm')),
              hcsf, hmk, Bf, sameRowLat_trans (genSameRowLat_of_fp hblk.sameLat) hlat0, hdetf, hBmf,
              hgs213_f, fun l hl hlm => by rw [gsSqQ_eq_of_sameRowBlock_ge hdet0 (by omega) hblk0m (by omega) hl]; exact hgs107 l hl,
              fun B' hB' hbl' hm1 => hlast78 B' hB' (step0_sameRowBlock_trans hblk0m hbl') hm1,
              hrow110_f, hB156_f, by rw [hprod_eq]; exact hpref0, by rw [hprod_eq]; exact hdet_le0, hcap_f, hprod_f⟩ }
      j_rem1 := fun m j hm40 hmk hjm hlt2 s ⟨_, B, hlat, hdet, hBm, hgs213, hgs107, hlast78, hrow110, hB156, hpref, hdet_le, hcap, hprod0, _, hno⟩ =>
        ⟨hmk, B, hlat, hdet, hBm, hgs213, fun l hl _ => hgs107 l hl, hlast78, hrow110, hB156, hpref, hdet_le, fun t ht htk => by
          by_cases htj : t < j
          · exact hcap t htj htk
          · have hteq : t = j := by omega
            subst hteq
            exact bmax_cap_from_rem1 hm40 (by omega) hmk hjm (by omega) hdet (hno (by omega) hjm),
          fun T hT => by
            have hblk_id : SameRowBlock j (m - j) B B := ⟨sameRowLat_refl _, fun _ _ => rfl, fun _ _ => rfl,
              fun r hr _ => ⟨fun u => if u = r then 1 else 0, fun u hu => by dsimp only; rw [ite_eq_right (fun h => by subst h; omega)],
                fun c => by rw [Finset.sum_eq_single r (fun u _ hne => by dsimp only; rw [ite_eq_right hne, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]; dsimp only; rw [ite_eq_left rfl, one_mul]⟩⟩
            refine step0SufProd_extend hjm hmk hdet hdet hblk_id hprod0 ?_ T hT
            have h10065 := sqrt_suffix_det2m_le_10065 (by omega) hjm hdet (fun hj => hno hj hjm)
            have hmj1 : m - j = 1 := by omega
            have hlhs : Real.sqrt ((∏ r ∈ Finset.range (m - j), gsSqR B (j + r)) ^ ((1 : ℝ) / ((m - j : Nat) : ℝ))) = Real.sqrt (gsSqR B j) := by
              rw [hmj1, Finset.prod_range_one, Nat.add_zero, Nat.cast_one, div_one, Real.rpow_one]
            rw [hlhs] at h10065
            have hs1 : (1 : ℝ) ≤ step0SufR (m - j) := by rw [hmj1]; unfold step0SufR; norm_num [suffixBound10000Table]
            have hnn : 0 ≤ (10065 / 10000 : ℝ) * Real.sqrt ((∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ))) := by positivity
            calc Real.sqrt (gsSqR B j) ≤ 1 * ((10065 / 10000 : ℝ) * Real.sqrt ((∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)))) := by linarith only [h10065]
              _ ≤ step0SufR (m - j) * ((10065 / 10000 : ℝ) * Real.sqrt ((∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)))) := mul_le_mul_of_nonneg_right hs1 hnn
              _ = _ := by ring⟩
      j_postLLL := fun m j hm40 hmk hjm =>
        { q_mem := fun s1 s2 hmem ⟨hmk', B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h11p, h12⟩ =>
            ⟨hmk', B, h1, h2, fun r hr c hc => (hPB0_mem hmem r c).trans (h3 r hr c hc), h4, h5, h6, h7, h8, h9, h10, h11, h11p,
              by rw [hMU_mem hmem, hD_mem hmem]; exact h12⟩
          run := fun s ret hret hpc hra ⟨hx10, hx11, hx12, hx13, hx14, hx15⟩ ⟨_, B0, hlat0, hdet0, hBm0, hgs213, hgs_tail, hlast78, hrow110, hB156, hpref0, hdet_le0, hcap0, hprod0⟩ => by
            set det2m0 := (∏ i ∈ Finset.range m, gsSqR B0 i) ^ ((1 : ℝ) / (m : ℝ))
            have hdet0_pos : 0 < Real.sqrt det2m0 :=
              Real.sqrt_pos.mpr (Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => gsSqR_pos hdet0 i) _)
            obtain ⟨sf, Bf, r, hpcf, hmf, hcsf, hblk, hdetf_abs, hBmf, hgs213_f, hrow110_f, hB156_f, hcap_f, hprod_f, hchol_f⟩ :=
              step0_postLLL_cap_wide (jCap := j) (B_cap := bCap m det2m0)
                (P_cap := fun T => ∏ t ∈ Finset.range (j + 1), (1 + (step0SufR (m - t) * (10065 / 10000 : ℝ)) / (T / Real.sqrt det2m0)))
                hR.hT.hU.hM.hLLL hR.hT.hU.hM.hL hR.hT.hU.hM.hbLLL mem hk1 hk65 hmk (by omega) hdet0
                hBm0 hgs213 hrow110 hB156 hcap0
                (fun T hT => by
                  have h := hprod0 (T / Real.sqrt det2m0) (div_pos hT hdet0_pos)
                  have heq : Real.sqrt det2m0 * (T / Real.sqrt det2m0) = T := mul_div_cancel₀ T hdet0_pos.ne'
                  simpa only [det2m0, heq] using h)
                hret hpc hra hx10 hx11 hx12 hx13 hx14 hx15
            have hdetf : (Matrix.of Bf).det ≠ 0 := hchol_f.hdet
            have hprod_eq : ∏ i ∈ Finset.range m, gsSqR Bf i = ∏ i ∈ Finset.range m, gsSqR B0 i := by
              simpa only [Nat.zero_add] using prod_gsSqR_eq_of_sameRowBlock hdet0 (by omega : 0 + m ≤ k) hblk
            have hgs_last_f : gsSqQ Bf (m - 1) (by omega) ≤ (2 : ℚ) ^ 78 := hlast78 Bf hdetf hblk (by omega)
            have hgs107_f : ∀ l (hl : l < k), gsSqQ Bf l hl ≤ (2 : ℚ) ^ 107 := fun l hl => by
              by_cases hlm : l < m
              · have hlov : ∀ r (hr : r + 1 < m), gsSqQ Bf r (by omega) ≤ (136 / 100 : ℚ) * gsSqQ Bf (r + 1) (by omega) := fun r hr => by
                  have h := hchol_f.hlov r hr; simp only [gsSqS_zero, mul_one] at h; exact h
                have hchain : ∀ d (_ : l + d < m), gsSqQ Bf l hl ≤ (136 / 100 : ℚ) ^ d * gsSqQ Bf (l + d) (by omega) := by
                  intro d; induction d with
                  | zero => intro _; simp only [Nat.add_zero, pow_zero, one_mul, le_refl]
                  | succ d ih =>
                    intro hd
                    have hgs_eq : gsSqQ Bf (l + (d + 1)) (by omega) = gsSqQ Bf (l + d + 1) (by omega) := by congr 1
                    calc gsSqQ Bf l hl ≤ (136 / 100 : ℚ) ^ d * gsSqQ Bf (l + d) (by omega) := ih (by omega)
                      _ ≤ (136 / 100 : ℚ) ^ d * ((136 / 100 : ℚ) * gsSqQ Bf (l + d + 1) (by omega)) :=
                          mul_le_mul_of_nonneg_left (hlov (l + d) (by omega)) (by positivity)
                      _ = (136 / 100 : ℚ) ^ (d + 1) * gsSqQ Bf (l + (d + 1)) (by omega) := by rw [pow_succ, hgs_eq]; ring
                have hc := hchain (m - 1 - l) (by omega)
                have hpow : (136 / 100 : ℚ) ^ (m - 1 - l) ≤ (2 : ℚ) ^ 29 :=
                  (pow_le_pow_right₀ (by norm_num) (by omega : m - 1 - l ≤ 64)).trans step0_siegel_pow_64_le
                have hgs_m1 : gsSqQ Bf (l + (m - 1 - l)) (by omega) ≤ (2 : ℚ) ^ 78 := by
                  simpa only [show l + (m - 1 - l) = m - 1 by omega] using hgs_last_f
                calc gsSqQ Bf l hl ≤ (136 / 100 : ℚ) ^ (m - 1 - l) * gsSqQ Bf (l + (m - 1 - l)) (by omega) := hc
                  _ ≤ (2 : ℚ) ^ 29 * (2 : ℚ) ^ 78 := mul_le_mul hpow hgs_m1 (bStar_props Bf hdetf _ _).2.1.le (by positivity)
                  _ = (2 : ℚ) ^ 107 := by rw [← pow_add]
              · rw [gsSqQ_eq_of_sameRowBlock_ge hdet0 (by omega) hblk (by omega) hl]; exact hgs_tail l hl (by omega)
            exact ⟨sf, r, hpcf,
              fun ad had hn => hmf.rdW_eq had (fun hm' => hn (step0_lllRangeMod_imp_s8WorkMod hk65 (by omega : m ≤ 65) (by decide : 72 ≤ 584) hm')),
              hcsf, hmk, Bf, sameRowLat_trans (genSameRowLat_of_fp hblk.sameLat) hlat0, hdetf, hBmf, hgs213_f, hgs107_f,
              fun B' hB' hbl' hm1 => hlast78 B' hB' (step0_sameRowBlock_trans hblk hbl') hm1,
              hrow110_f, hB156_f, by rw [hprod_eq]; exact hpref0, by rw [hprod_eq]; exact hdet_le0,
              fun t ht htk => by rw [hprod_eq]; exact hcap_f t ht htk,
              fun T hT => by
                have h := hprod_f (Real.sqrt det2m0 * T) (mul_pos hdet0_pos hT)
                have hdiv : Real.sqrt det2m0 * T / Real.sqrt det2m0 = T := mul_div_cancel_left₀ T hdet0_pos.ne'
                simpa only [hprod_eq, det2m0, hdiv] using h,
              hchol_f⟩ }
      j_chol := fun m j hm40 hmk hjm =>
        { q_mem := fun s1 s2 hmem ⟨hDp, hJ0, hJnz⟩ => by
            have hDeq : ∀ i, getU s2 (dEntryAddr sb i) 14 = getU s1 (dEntryAddr sb i) 14 := fun i =>
              getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
            have hD0_hi : getU s2 (dEntryAddr sb 0 + 48) 2 = getU s1 (dEntryAddr sb 0 + 48) 2 :=
              getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
            have hTeq : certifiedTSq m 384 (fun i => getU s2 (dEntryAddr sb i) 14) =
                certifiedTSq m 384 (fun i => getU s1 (dEntryAddr sb i) 14) :=
              s0r_certifiedTSq_congr fun i _ => hDeq i
            have hSp : ∑ i ∈ Finset.range (j + 1), log2Fp32 (getU s2 (dEntryAddr sb i) 14) =
                ∑ i ∈ Finset.range (j + 1), log2Fp32 (getU s1 (dEntryAddr sb i) 14) :=
              Finset.sum_congr rfl fun i _ => by rw [hDeq i]
            have hSf : ∑ i ∈ Finset.range m, log2Fp32 (getU s2 (dEntryAddr sb i) 14) =
                ∑ i ∈ Finset.range m, log2Fp32 (getU s1 (dEntryAddr sb i) 14) :=
              Finset.sum_congr rfl fun i _ => by rw [hDeq i]
            refine ⟨fun i hi => by rw [hDeq i]; exact hDp i hi, fun hj0 => ?_, fun hjnz => ?_⟩
            · obtain ⟨hTlt, hWin, hDrop⟩ := hJ0 hj0
              refine ⟨hTeq.symm ▸ hTlt, fun hle => ?_, fun s' hme' => ?_⟩
              · rw [hD0_hi, hTeq] at hle
                obtain ⟨B, h1, h2, h3, h4, h5⟩ := hWin hle
                exact ⟨B, h1, h2, fun c hc => (hPB0_mem hmem 0 c).trans (h3 c hc), h4, h5⟩
              · have hme1 : MemExcept s1 s' (CertTSqMod sb) := fun ad had hn => by
                  rw [hme'.rdW_eq had hn]; unfold rdW MachineState.getMem; rw [hmem]
                simpa only [hSp, hSf] using hDrop s' hme1
            · obtain ⟨hlt, heq⟩ := hJnz hjnz
              refine ⟨fun hjlt => ?_, fun hjeq => ?_⟩
              · rw [hSp, hSf]
                refine ⟨fun h => ?_, fun h => ?_⟩
                · obtain ⟨hmk', B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := (hlt hjlt).1 h
                  exact ⟨hmk', B, h1, h2, fun r hr c hc => (hPB0_mem hmem r c).trans (h3 r hr c hc), h4, h5, h6, h7, h8, h9, h10⟩
                · obtain ⟨hmk', B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h11p, h12, h13⟩ := (hlt hjlt).2 h
                  exact ⟨hmk', B, h1, h2, fun r hr c hc => (hPB0_mem hmem r c).trans (h3 r hr c hc), h4, h5, h6, h7, h8, h9, h10, h11, h11p,
                    fun hj' => by rw [hMU_mem hmem, hD_mem hmem]; exact h12 hj', h13⟩
              · obtain ⟨hmk', B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h11p, h12, h13⟩ := heq hjeq
                exact ⟨hmk', B, h1, h2, fun r hr c hc => (hPB0_mem hmem r c).trans (h3 r hr c hc), h4, h5, h6, h7, h8, h9, h10, h11, h11p,
                  fun hj' => by rw [hMU_mem hmem, hD_mem hmem]; exact h12 hj', h13⟩
          run := fun s ret hret hpc hra ⟨hx10, hx11, hx12, hx13⟩ ⟨_, B, hlat, hdet, hBm, hgs213, hgs107, hlast78, hrow110, hB156, hpref, hdet_le, hcap, hprod, hchol0⟩ => by
            have hB0_eq : stateToMat sb m B s = B := by
              funext r c; dsimp only [stateToMat]; split_ifs with hrm
              · exact hBm r.val r.isLt c.val c.isLt
              · rfl
            obtain ⟨sf, r, hpcf, hmf, hcsf, _, hchol_f⟩ :=
              step0_fpCholRefresh_lo0 hR.hCholRef hR.hT.hU.hM.hS hR.hbCholRef mem hk1 hk65 hmk hB0_eq hdet
                (fun l hl => (hgs213 l hl).trans (pow_le_pow_right₀ (by norm_num) (by decide : 213 ≤ 302)))
                (fun r' hr' => (hrow110 r' (by omega)).trans (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide : 110 ≤ 156)) 2))
                hchol0.hmu
                (fun a ha => by have h := hchol0.hlov a ha; simpa only [mul_one] using h)
                (fun _ => by rw [gsSqS_zero]; exact gsSqQ_zero_ge_one hk1 hdet)
                hret hpc hra hx10 hx11 hx12 hx13
            have hBmf : ∀ r' (hr' : r' < k) c (hc : c < k), getS sf (bEntryAddr sb k r' c) 4 = B ⟨r', hr'⟩ ⟨c, hc⟩ := fun r' hr' c hc => by
              have hmul : r' * k + c < 65 * 65 := by
                have := Nat.mul_le_mul (show r' + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
              exact (getS_congr fun w hw => hmf.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0 REGION_AB_BYTES at *; omega) (by
                unfold CholRefreshMod CholMod StoreRowMod InRange bEntryAddr muTriAddr dEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_D OFF_DIVTMP OFF_S0_STK
                rintro (h | h | ⟨i', _, hi'm, h'⟩)
                · omega
                · omega
                · rcases h' with h' | ⟨j', _, h'⟩ | h'
                  · omega
                  · have : i' * (i' - 1) / 2 + j' < 2080 := by
                      have := Nat.mul_le_mul (show i' ≤ 64 by omega) (show i' - 1 ≤ 63 by omega); omega
                    omega
                  · omega)).trans (hBm r' hr' c hc)
            obtain ⟨hD_posZ, hD_lo, hD_hi⟩ := fpCholeskyTight_D_bounds hk65 hmk hchol_f
            have hDu_eq : ∀ i < m, getU sf (dEntryAddr sb i) 14 = (getS sf (dEntryAddr sb i) 14).toNat :=
              fun i hi => getU_dEntry_eq_toNat (hD_posZ i hi)
            have hD_posN : ∀ i < m, 0 < getU sf (dEntryAddr sb i) 14 := fun i hi => by
              rw [hDu_eq i hi]; have := hD_posZ i hi; omega
            have hD_lo' : ∀ i < m, (1 - 1 / (2 : ℝ) ^ 36) * gsSqR B i ≤ (getU sf (dEntryAddr sb i) 14 : ℝ) / (2 : ℝ) ^ 384 :=
              fun i hi => by rw [hDu_eq i hi]; exact hD_lo i hi
            have hD_hi' : ∀ i < m, (getU sf (dEntryAddr sb i) 14 : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + 1 / (2 : ℝ) ^ 36) * gsSqR B i :=
              fun i hi => by rw [hDu_eq i hi]; exact hD_hi i hi
            have hr_pos : ∀ i < m, 0 < gsSqR B i := fun i _ => gsSqR_pos hdet i
            have hdet_ge1 : (1 : ℝ) ≤ ∏ i ∈ Finset.range m, gsSqR B i := prod_gsSqR_ge_one hdet hmk
            have hη0 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ 36 := by positivity
            have hmod_sf : MemExcept s sf (S8WorkMod sb 584) := fun ad had hn =>
              hmf.rdW_eq had (fun hm' => hn (by
                unfold CholRefreshMod CholMod StoreRowMod InRange muTriAddr dEntryAddr OFF_R_ROW OFF_MU OFF_D OFF_DIVTMP OFF_S0_STK at hm'
                unfold S8WorkMod InRange OFF_S0_STK OFF_FP_TB OFF_BESTX
                rcases hm' with h | h | ⟨i', _, hi'm, h'⟩
                · left; omega
                · right; left; omega
                · rcases h' with h' | ⟨j', _, h'⟩ | h'
                  · right; left; omega
                  · have : i' * (i' - 1) / 2 + j' < 2080 := by
                      have := Nat.mul_le_mul (show i' ≤ 64 by omega) (show i' - 1 ≤ 63 by omega); omega
                    right; left; omega
                  · right; left; omega))
            have hmk_outer_of_drop : ∀ s', (∀ r' (hr' : r' < k) c (hc : c < k), getS s' (bEntryAddr sb k r' c) 4 = B ⟨r', hr'⟩ ⟨c, hc⟩) →
                j + 1 < m →
                m * (∑ i ∈ Finset.range (j + 1), log2Fp32 (getU sf (dEntryAddr sb i) 14)) + 4 * m * (j + 1) ≤
                  (j + 1) * (∑ i ∈ Finset.range m, log2Fp32 (getU sf (dEntryAddr sb i) 14)) →
                Step0OuterInv basis sb (j + 1) s' := fun s' hBm' hjlt hdrop => by
              have hmono := step0_pref_le_of_drop (by omega) hjlt hη0 le_rfl hr_pos hD_posN hD_lo' hD_hi' hdrop
              have hdet_nn : 0 ≤ (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)) :=
                Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (gsSqR_pos hdet i).le) _
              have hcap78 := bCap_le_two_pow_78 hm40 (by omega) hdet_nn hdet_le
              exact ⟨by omega, B, hlat, hdet, hBm', hgs213,
                fun l hl hlk => by
                  have hR : (gsSqQ B l hlk : ℝ) ≤ (2 : ℝ) ^ 78 := (hcap l (by omega) hlk).trans hcap78
                  exact_mod_cast hR,
                fun l hl _ => hgs107 l hl, hrow110, hB156, hmono.trans hpref, hmono.trans hdet_le⟩
            have hmk_jinv_of_nodrop : ∀ s', (∀ r' (hr' : r' < k) c (hc : c < k), getS s' (bEntryAddr sb k r' c) 4 = B ⟨r', hr'⟩ ⟨c, hc⟩) →
                FPCholeskyInvTight B (fun a b => getS s' (muTriAddr sb a b) 7) (fun a => getS s' (dEntryAddr sb a) 14) m 384 0 (136 / 100) (fun _ => 1) →
                (j + 1 < m → ¬(m * (∑ i ∈ Finset.range (j + 1), log2Fp32 (getU sf (dEntryAddr sb i) 14)) + 4 * m * (j + 1) ≤
                  (j + 1) * (∑ i ∈ Finset.range m, log2Fp32 (getU sf (dEntryAddr sb i) 14)))) →
                Step0JInv basis sb m (j + 1) s' := fun s' hBm' hchol' hnd =>
              ⟨hmk, B, hlat, hdet, hBm', hgs213, hgs107, hlast78, hrow110, hB156, hpref, hdet_le,
                fun t ht htk => hcap t (by omega) htk, hprod, fun _ => hchol',
                fun _ hjlt => (prefix_drop_log2Fp_sound (m := m) (j := j) (P := 384) (by omega) (by omega) hη0 le_rfl hr_pos hD_posN hD_lo' hD_hi').2 (Nat.lt_of_not_le (hnd hjlt))⟩
            refine ⟨sf, r, hpcf, hmod_sf, hcsf, hD_posN, fun hj0 => ?_, fun _ => ?_⟩
            · have hTlt := certifiedTSq_lt_two_pow_128_of_le_65 (by omega) hη0 le_rfl hr_pos hdet_ge1 hD_posN hD_hi' hdet_le
              refine ⟨hTlt, fun hle => ?_, fun s' hme' => ?_⟩
              · have hgs0_lt128 : gsSqQ B 0 hk1 < (2 : ℚ) ^ 128 :=
                  (hgs107 0 hk1).trans_lt (pow_lt_pow_right₀ (by norm_num) (by decide : 107 < 128))
                have hsq_eq := getU_d0_hi2_eq_sqNorm hk1 hdet (hchol_f.hD0_exact (by omega)) hgs0_lt128
                rw [hsq_eq] at hle
                have hT_le_gam := certifiedTSq_le_gamma_sq (m := m) (P := 384) (by omega) hη0 le_rfl hr_pos hdet_ge1 hD_posN hD_hi'
                have hgs0_R : gsSqR B 0 = ((∑ c : Fin k, (B ⟨0, hk1⟩ c).natAbs ^ 2 : Nat) : ℝ) := by
                  rw [gsSqQ_zero_eq_squaredNorm hk1 hdet]; unfold squaredNorm
                  push_cast; refine Finset.sum_congr rfl fun c _ => ?_
                  rw [← Int.cast_natCast, ← Int.cast_pow, ← Int.cast_pow, Int.natAbs_sq]
                have hgs0_gam : gsSqR B 0 ≤ ((GAMMA_NUM : ℝ) / (GAMMA_DEN : ℝ)) ^ 2 *
                    (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)) := by
                  rw [hgs0_R]; exact ((Nat.cast_le (α := ℝ)).mpr hle).trans hT_le_gam
                obtain ⟨hi64, hshort⟩ := hermite_and_int64_of_gsSq0_le hk1 hlat hdet hgs0_gam hpref hdet_le
                exact ⟨B, hlat, hdet, fun c hc => hBmf 0 hk1 c hc, hi64, hshort⟩
              · have hBm' : ∀ r' (hr' : r' < k) c (hc : c < k), getS s' (bEntryAddr sb k r' c) 4 = B ⟨r', hr'⟩ ⟨c, hc⟩ := fun r' hr' c hc => by
                  have hmul : r' * k + c < 65 * 65 := by
                    have := Nat.mul_le_mul (show r' + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
                  exact (getS_congr fun w hw => hme'.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0 REGION_AB_BYTES at *; omega)
                    (by unfold CertTSqMod InRange bEntryAddr Step0.OFF_PB0 Step0.OFF_T_SQ OFF_DIVTMP; omega)).trans (hBmf r' hr' c hc)
                have hD' : ∀ a < m, getS s' (dEntryAddr sb a) 14 = getS sf (dEntryAddr sb a) 14 := fun a ha =>
                  getS_congr fun w hw => hme'.rdW_eq (by unfold dEntryAddr OFF_D REGION_AB_BYTES at *; omega)
                    (by unfold CertTSqMod InRange dEntryAddr OFF_D Step0.OFF_T_SQ OFF_DIVTMP; omega)
                have hMU' : ∀ a < m, ∀ b < a, getS s' (muTriAddr sb a b) 7 = getS sf (muTriAddr sb a b) 7 := fun a ha b hb => by
                  have htri : a * (a - 1) / 2 + b < 2080 := by
                    have := Nat.mul_le_mul (show a ≤ 64 by omega) (show a - 1 ≤ 63 by omega); omega
                  exact getS_congr fun w hw => hme'.rdW_eq (by unfold muTriAddr OFF_MU REGION_AB_BYTES at *; omega)
                    (by unfold CertTSqMod InRange muTriAddr OFF_MU Step0.OFF_T_SQ OFF_DIVTMP; omega)
                have hchol' : FPCholeskyInvTight B (fun a b => getS s' (muTriAddr sb a b) 7)
                    (fun a => getS s' (dEntryAddr sb a) 14) m 384 0 (136 / 100) (fun _ => 1) :=
                  ⟨hchol_f.hi, hchol_f.hdet, hchol_f.halpha_ge, hchol_f.halpha_le, hchol_f.hG_ge1, hchol_f.hG_le,
                    hchol_f.hG_big, hchol_f.hlow0, fun h0 => by rw [hD' 0 h0]; exact hchol_f.hD0_exact h0,
                    hchol_f.hmu, hchol_f.hlov, fun a ha => by rw [hD' a ha]; exact hchol_f.hD_err a ha,
                    fun a b ha hb => by rw [hMU' a ha b hb]; exact hchol_f.hMU_err a b ha hb,
                    fun a ha ha0 => by rw [hMU' a ha 0 ha0]; exact hchol_f.hMU0_err a ha ha0⟩
                exact ⟨fun hjlt => ⟨hmk_outer_of_drop s' hBm' hjlt, fun hnd => hmk_jinv_of_nodrop s' hBm' hchol' (fun _ => hnd)⟩,
                  fun hjeq => hmk_jinv_of_nodrop s' hBm' hchol' (fun h => by omega)⟩
            · exact ⟨fun hjlt => ⟨hmk_outer_of_drop sf hBmf hjlt, fun hnd => hmk_jinv_of_nodrop sf hBmf hchol_f (fun _ => hnd)⟩,
                fun hjeq => hmk_jinv_of_nodrop sf hBmf hchol_f (fun h => by omega)⟩ }
      j_handoff := fun m hm40 hmk s ⟨_, B, hlat, hdet, hBm, _, _, _, _, _, hpref, hdet_le, hcap, hprod, hchol_fn, _⟩ => by
        have hchol := hchol_fn (by omega)
        obtain ⟨hD_posZ, hD_lo, hD_hi⟩ := fpCholeskyTight_D_bounds hk65 hmk hchol
        have hDu_eq : ∀ i < m, getU s (dEntryAddr sb i) 14 = (getS s (dEntryAddr sb i) 14).toNat :=
          fun i hi => getU_dEntry_eq_toNat (hD_posZ i hi)
        have hD_posN : ∀ i < m, 0 < getU s (dEntryAddr sb i) 14 := fun i hi => by
          rw [hDu_eq i hi]; have := hD_posZ i hi; omega
        have hD_lo' : ∀ i < m, (1 - 1 / (2 : ℝ) ^ 36) * gsSqR B i ≤ (getU s (dEntryAddr sb i) 14 : ℝ) / (2 : ℝ) ^ 384 :=
          fun i hi => by rw [hDu_eq i hi]; exact hD_lo i hi
        have hD_hi' : ∀ i < m, (getU s (dEntryAddr sb i) 14 : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + 1 / (2 : ℝ) ^ 36) * gsSqR B i :=
          fun i hi => by rw [hDu_eq i hi]; exact hD_hi i hi
        have hr_pos : ∀ i < m, 0 < gsSqR B i := fun i _ => gsSqR_pos hdet i
        have hdet_ge1 : (1 : ℝ) ≤ ∏ i ∈ Finset.range m, gsSqR B i := prod_gsSqR_ge_one hdet hmk
        have hη0 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ 36 := by positivity
        have hdet_nn : 0 ≤ (∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ)) :=
          Real.rpow_nonneg (Finset.prod_nonneg fun i _ => (gsSqR_pos hdet i).le) _
        have hcap78 := bCap_le_two_pow_78 hm40 (by omega) hdet_nn hdet_le
        have hB_gs : ∀ l (hl : l < m) (hlk : l < k), gsSqQ B l hlk ≤ (2 : ℚ) ^ 78 := fun l hl hlk => by
          have hR : (gsSqQ B l hlk : ℝ) ≤ (2 : ℝ) ^ 78 := (hcap l hl hlk).trans hcap78
          exact_mod_cast hR
        have hB_row : ∀ r (hr : r < m) (hrk : r < k), rowSqQ B r hrk ≤ (2 : ℚ) ^ 83 := fun r hr hrk =>
          rowSqQ_le_two_pow_83_of_sr hdet (by omega) hmk hchol.hmu (fun l hl => hB_gs l hl (by omega)) r hr
        have hB_bmax : ∀ j < m, Real.sqrt (gsSqR B j) ≤
            Real.exp ((bmaxLogBound m : ℝ) / (SCALE : ℝ)) *
              Real.sqrt ((∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ))) := fun j hj => by
          have hc := hcap j hj (by omega)
          unfold bCap at hc
          have hgs_eq : gsSqR B j = (gsSqQ B j (by omega) : ℝ) := by unfold gsSqR; rw [dite_eq_left (by omega)]
          rw [hgs_eq]
          have hsq := Real.sqrt_le_sqrt hc
          rw [Real.sqrt_mul (Real.exp_pos _).le,
              show 2 * (bmaxLogBound m : ℝ) / (SCALE : ℝ) =
                (bmaxLogBound m : ℝ) / (SCALE : ℝ) + (bmaxLogBound m : ℝ) / (SCALE : ℝ) by ring,
              Real.exp_add, ← sq, Real.sqrt_sq (Real.exp_pos _).le] at hsq
          exact hsq
        obtain ⟨havg_lo, havg_hi, _, _, _, _⟩ :=
          detSqFp32_sound_65 (by omega : 1 ≤ m) hη0 le_rfl hr_pos hdet_ge1 hD_posN hD_lo' hD_hi' hdet_le
        have hTlt := certifiedTSq_lt_two_pow_128_of_le_65 (by omega) hη0 le_rfl hr_pos hdet_ge1 hD_posN hD_hi' hdet_le
        exact ⟨⟨hmk, B, hlat, hdet, fun r _ hrk c hc => hBm r hrk c hc, hB_gs, hB_row, hdet_le, hB_bmax, hprod, hpref, hchol⟩,
          hD_posN, hTlt, havg_lo, havg_hi⟩
      hW_cert := fun s1 s2 hme ⟨B, h1, h2, h3, h4, h5⟩ =>
        ⟨B, h1, h2, fun c hc => (getS_congr fun w hw => hme.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0 REGION_AB_BYTES at *; omega)
          (by unfold CertTSqMod InRange bEntryAddr Step0.OFF_PB0 Step0.OFF_T_SQ OFF_DIVTMP; omega)).trans (h3 c hc), h4, h5⟩
      hO_pref := fun m s1 s2 hme ⟨hmk, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
        ⟨hmk, B, h1, h2, fun r hr c hc => (hPB0_stk (by decide) hme r hr c hc).trans (h3 r hr c hc), h4, h5, h6, h7, h8, h9, h10⟩
      hJ_pref := fun m j s1 s2 hme ⟨hmk, B, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h11p, h12, h13⟩ => by
        have hdmu := dmuPrefixEq_of_stk (a := m) (by omega) (by omega) (by decide) hme
        refine ⟨hmk, B, h1, h2, fun r hr c hc => (hPB0_stk (by decide) hme r hr c hc).trans (h3 r hr c hc),
          h4, h5, h6, h7, h8, h9, h10, h11, h11p, fun hj => ?_, h13⟩
        have hc := h12 hj
        exact ⟨hc.hi, hc.hdet, hc.halpha_ge, hc.halpha_le, hc.hG_ge1, hc.hG_le, hc.hG_big, hc.hlow0,
          fun h0 => by rw [hdmu.1 0 h0]; exact hc.hD0_exact h0,
          hc.hmu, hc.hlov,
          fun a ha => by rw [hdmu.1 a ha]; exact hc.hD_err a ha,
          fun a b ha hb => by rw [hdmu.2 a ha b hb]; exact hc.hMU_err a b ha hb,
          fun a ha ha0 => by rw [hdmu.2 a ha 0 ha0]; exact hc.hMU0_err a ha ha0⟩
      hH_post := fun m s1 s2 hme ⟨hmk, B, h1, h2, h3, h4, h5, h6, h7, h8, h8p, h9⟩ => by
        have hBm_eq : ∀ r (hr : r < m) c (hc : c < k), getS s2 (bEntryAddr sb k r c) 4 = getS s1 (bEntryAddr sb k r c) 4 := fun r hr c hc => by
          have hmul : r * k + c < 65 * 65 := by
            have := Nat.mul_le_mul (show r + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at this; omega
          exact getS_congr fun w hw => hme.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0 REGION_AB_BYTES at *; omega)
            (by unfold CertTSqMod InRange bEntryAddr Step0.OFF_PB0 Step0.OFF_B_ORIG Step0.OFF_M_ACTIVE Step0.OFF_T_SQ OFF_DIVTMP OFF_S0_STK; omega)
        have hD_eq : ∀ a < m, getS s2 (dEntryAddr sb a) 14 = getS s1 (dEntryAddr sb a) 14 := fun a ha =>
          getS_congr fun w hw => hme.rdW_eq (by unfold dEntryAddr OFF_D REGION_AB_BYTES at *; omega)
            (by unfold CertTSqMod InRange dEntryAddr OFF_D Step0.OFF_B_ORIG Step0.OFF_M_ACTIVE Step0.OFF_T_SQ OFF_DIVTMP OFF_S0_STK; omega)
        have hMU_eq : ∀ a < m, ∀ b < a, getS s2 (muTriAddr sb a b) 7 = getS s1 (muTriAddr sb a b) 7 := fun a ha b hb => by
          have htri : a * (a - 1) / 2 + b < 2080 := by
            have := Nat.mul_le_mul (show a ≤ 64 by omega) (show a - 1 ≤ 63 by omega); omega
          exact getS_congr fun w hw => hme.rdW_eq (by unfold muTriAddr OFF_MU REGION_AB_BYTES at *; omega)
            (by unfold CertTSqMod InRange muTriAddr OFF_MU Step0.OFF_B_ORIG Step0.OFF_M_ACTIVE Step0.OFF_T_SQ OFF_DIVTMP OFF_S0_STK; omega)
        exact ⟨hmk, B, h1, h2, fun r hr hrk c hc => (hBm_eq r hr c hc).trans (h3 r hr hrk c hc), h4, h5, h6, h7, h8, h8p,
          ⟨h9.hi, h9.hdet, h9.halpha_ge, h9.halpha_le, h9.hG_ge1, h9.hG_le, h9.hG_big, h9.hlow0,
            fun h0 => by rw [hD_eq 0 h0]; exact h9.hD0_exact h0, h9.hmu, h9.hlov,
            fun a ha => by rw [hD_eq a ha]; exact h9.hD_err a ha,
            fun a b ha hb => by rw [hMU_eq a ha b hb]; exact h9.hMU_err a b ha hb,
            fun a ha ha0 => by rw [hMU_eq a ha 0 ha0]; exact h9.hMU0_err a ha ha0⟩⟩
      hW_out := fun outPtr hdisj s1 s2 hmo ⟨B, h1, h2, h3, h4, h5⟩ =>
        ⟨B, h1, h2, fun c hc => (getS_congr fun w hw => hmo _ (by unfold bEntryAddr Step0.OFF_PB0 REGION_AB_BYTES at *; omega) (by
          unfold bEntryAddr Step0.OFF_PB0 REGION_AB_BYTES at *
          rcases hdisj with h | h <;> omega)).trans (h3 c hc), h4, h5⟩ }

-- =====================================================================
-- Section 3: Master Headline Theorem (`fullStep0_run_spec`)
-- =====================================================================

private theorem bufOk_input_dim65 {image : Image} {p k : Nat}
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) :
    BufOk (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN) image
      (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).input.1 (1 + k * k) false := by
  have ⟨hinEq, hinLe⟩ := inputBytes_le hk hkp hp
  unfold dimensionRegions DIMENSION_INPUT_BASE
  dsimp only
  rw [hinEq]
  refine ⟨by omega, by unfold MEMORY_BYTES; omega, fun i hi => ?_⟩
  unfold MemoryRegions.permits regionContains
  have h1 : 0x200000 ≤ 0x200000 + 8 * i := by omega
  have h2 : 0x200000 + 8 * i + 8 ≤ 0x200000 + 8 * (1 + k * k) := by omega
  have hdec : decide (0x200000 ≤ 0x200000 + 8 * i ∧ 0x200000 + 8 * i + 8 ≤ 0x200000 + 8 * (1 + k * k)) = true :=
    decide_eq_true ⟨h1, h2⟩
  rw [hdec]; simp only [Bool.true_or]

/-- **Master Verified Step 0 Bridge (`fullStep0_run_spec`):**
Instantiates `step0RunCode` on `FullImage.fullImage` across ALL `1 ≤ k ≤ p ≤ 65` and ALL
`RiscvDimensionInput p basis`, matching `TrialLoopModel.Step0Step1Contract.step0_spec` verbatim! -/
theorem fullStep0_run_spec {p k ret : Nat} {basis : Basis k} {s0 : State}
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 65) (hIn : RiscvDimensionInput p basis)
    (hBasis : let inPtr := (dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).input.1
      ∀ i j : Fin k, (rdW s0 (inPtr + 8 * (1 + i.val * k + j.val))).toInt = basis i j)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt fullTrialBases.step0Run)
    (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 (dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).input.1)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 (dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).output.1)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 (dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1) :
    let regs := dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN
    let sb := regs.scratch.1
    let outPtr := regs.output.1
    ∃ sf : State,
      GuardedRunsLe regs fullImage s0 sf STEP0_MAX_CYC STEP0_MAX_CYC ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (Step0Written sb outPtr k) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      ((sf.getReg .x10 = 1#64 ∧
        HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec sf outPtr k)) ∨
       (∃ m detSqFp32,
        sf.getReg .x10 = 0#64 ∧ sf.getReg .x11 = BitVec.ofNat 64 m ∧
        40 ≤ m ∧ m ≤ k ∧
        2 ^ 32 ≤ detSqFp32 ∧ detSqFp32 < 2 ^ 105 ∧
        rdW sf (sb + 0) = BitVec.ofNat 64 (detSqFp32 % 2 ^ 64) ∧
        rdW sf (sb + 8) = BitVec.ofNat 64 (detSqFp32 / 2 ^ 64) ∧
        ∃ B_act D_s0 η_s0,
          Step0HandoffData p k m detSqFp32 fullImage basis B_act D_s0 η_s0 sf ∧
          (∀ i < m, (1 - η_s0) * gsSqR B_act i ≤ (D_s0 i : ℝ) / (2 : ℝ) ^ 384))) := by
  intro regs sb outPtr
  have hk1 : 1 ≤ k := hk
  have hk65 : k ≤ 65 := by omega
  have hval := dimensionLayoutValid_all fullImage_byteSize_lt fullImage_data_le hk hkp hp
  have ⟨halign, hsb_le⟩ := scratch_base_aligned (image := fullImage) hk hkp hp
  have hsz := scratch_size_ge fullImage_byteSize_lt hk hkp hp
  have mem : Step0Mem regs fullImage sb :=
    { hsb_ok := by
        have h := bufOk_of_scratch (off := 0) (L := REGION_AB_WORDS) (w := true) hval halign (by decide)
          (by unfold REGION_AB_WORDS REGION_AB_BYTES at *; omega)
        rwa [Nat.add_zero] at h
      hsb_lt := by
        dsimp only [sb, regs]
        unfold REGION_AB_BYTES
        omega }
  have hin : BufOk regs fullImage regs.input.1 (1 + k * k) false := bufOk_input_dim65 hk hkp hp
  have hout : BufOk regs fullImage outPtr k true := bufOk_output hk hkp hp
  have ⟨hinEq, hinLe⟩ := inputBytes_le hk hkp hp
  have ⟨houtEq, houtLe⟩ := outputBytes_le hk hkp hp
  have hdisj_in : regs.input.1 + 8 * (1 + k * k) ≤ sb ∨ sb + REGION_AB_BYTES ≤ regs.input.1 := by
    left; dsimp only [sb, regs]; unfold dimensionRegions riscvDimensionOutputBase DIMENSION_INPUT_BASE
    dsimp only; rw [hinEq, houtEq]; omega
  have hdisj_out : outPtr + 8 * k ≤ sb ∨ sb + REGION_AB_BYTES ≤ outPtr := by
    left; dsimp only [sb, outPtr, regs]; unfold dimensionRegions
    dsimp only; rw [houtEq]
  obtain ⟨hR, hslice, hmy, _, _, _⟩ := fullImage_step0All_slicesOk
  have hLoadInv : ∀ sL : State,
      (∀ r < k, ∀ c < k, getS sL (bEntryAddr sb k r c) 4 = (rdW s0 (regs.input.1 + 8 + 8 * (c * k + r))).toInt) →
      Step0OuterInv basis sb k sL := fun sL hBL => by
    have hdet0 : (Matrix.of (basisRows basis)).det ≠ 0 := by rw [basisRows_det]; exact hIn.1
    have hgs66 : ∀ l (hl : l < k), gsSqQ (basisRows basis) l hl ≤ (65 : ℚ) * (2 : ℚ) ^ 66 :=
      basisRows_gsSqQ_le hk hkp hp hIn
    have h65_78 : (65 : ℚ) * (2 : ℚ) ^ 66 ≤ (2 : ℚ) ^ 78 := by
      have h1 : (65 : ℚ) ≤ (2 : ℚ) ^ 12 := by norm_num
      calc (65 : ℚ) * (2 : ℚ) ^ 66 ≤ (2 : ℚ) ^ 12 * (2 : ℚ) ^ 66 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 : ℚ) ^ 78 := by rw [← pow_add]
    have hdet_eq : (∏ i ∈ Finset.range k, gsSqR (basisRows basis) i) ^ ((1 : ℝ) / (k : ℝ)) =
        (|(basis.det : ℝ)|) ^ ((2 : ℝ) / (k : ℝ)) := by
      rw [prod_gsSqR_self_eq_det_sq hdet0, basisRows_det,
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _)]
      congr 1; push_cast; ring
    refine ⟨le_rfl, basisRows basis, sameRowLat_refl _, hdet0,
      fun r hr c hc => by
        rw [hBL r hr c hc, show regs.input.1 + 8 + 8 * (c * k + r) = regs.input.1 + 8 * (1 + c * k + r) by omega]
        exact hBasis ⟨c, hc⟩ ⟨r, hr⟩,
      fun l hl => (hgs66 l hl).trans (h65_78.trans (pow_le_pow_right₀ (by norm_num) (by decide : 78 ≤ 213))),
      fun l _ hl => (hgs66 l hl).trans h65_78,
      fun l hl hge => absurd hl (by omega),
      fun r hr => (basisRows_rowSq_le hk hkp hp hIn r hr).trans (h65_78.trans (by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by decide : 78 ≤ 220))),
      fun r hr c => by
        have hlt := basisRows_entry_lt hk hkp hp hIn ⟨r, hr⟩ c
        have hZ : |basisRows basis ⟨r, hr⟩ c| ≤ (2 : Int) ^ 33 := by
          have := Int.ofNat_le.mpr hlt.le
          simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using this
        exact (show |(basisRows basis ⟨r, hr⟩ c : ℚ)| ≤ (2 : ℚ) ^ 33 by exact_mod_cast hZ).trans
          (pow_le_pow_right₀ (by norm_num) (by decide : 33 ≤ 156)),
      hdet_eq.le, det2m_le_65_mul_two_pow_66_of_gsSq_le hdet0 hk1 le_rfl hgs66⟩
  have C := step0_build_calls (regions := regs) (image := fullImage) (R := fullStep0Lay.R) (basis := basis) hR mem hk1 hk65
  obtain ⟨sf, r, hpcf, hmf, hcsf, hpost⟩ :=
    step0Run_spec_disj (cyStep := cyStepTight) hslice hR hmy mem hin hout hdisj_in hdisj_out hk1 hk65 hret hLoadInv C
      hpc hra hx10 hx11 hx12 hx13
  have hcy := step0_s0rCyOut_le_STEP0_MAX_CYC hk65
  have hwr : MemExcept s0 sf (Step0Written sb outPtr k) := fun ad had hn =>
    hmf.rdW_eq had (fun hm' => hn (by
      rcases hm' with h1 | h2
      · left; unfold InRange REGION_AB_BYTES at h1; unfold InRange REGION_C_OFF; omega
      · right; exact h2))
  refine ⟨sf, r.mono hcy hcy, hpcf, hwr, hcsf, ?_⟩
  rcases hpost with ⟨hx10f, ⟨B, hlat, hdet, hBm0, hi64, hshort⟩, hout_eq⟩ |
      ⟨m, hm40, hmk, hx10f, hx11f, _, ⟨_, B, hlat, hdet, hBmf, hB_gs, hB_row, hdet2m_le, hB_bmax, hsuf_prod, hpref, hchol⟩,
       hT_eq, hdet_eq, _, _, hBorig_eq⟩
  · left
    have hv_eq : readOutVec sf outPtr k = B ⟨0, hk1⟩ := funext fun c => by
      unfold readOutVec; rw [hout_eq c.val c.isLt]
      exact rdW_toInt_eq_getS4_of_abs_lt (hBm0 c.val c.isLt) (hi64 c.val c.isLt).1 (hi64 c.val c.isLt).2
    rw [hv_eq]
    exact ⟨hx10f, hshort⟩
  · right
    set D_s0 : Nat → Nat := fun i => getU sf (dEntryAddr sb i) 14
    set detVal : Nat := detSqFp32 m D_s0
    obtain ⟨hD_posZ, hD_lo, hD_hi⟩ := fpCholeskyTight_D_bounds hk65 hmk hchol
    have hDu_eq : ∀ i < m, D_s0 i = (getS sf (dEntryAddr sb i) 14).toNat :=
      fun i hi => getU_dEntry_eq_toNat (hD_posZ i hi)
    have hD_posN : ∀ i < m, 0 < D_s0 i := fun i hi => by
      rw [hDu_eq i hi]
      exact Nat.pos_of_ne_zero fun h0 => not_lt_of_ge (Int.toNat_eq_zero.mp h0) (hD_posZ i hi)
    have hD_lo' : ∀ i < m, (1 - 1 / (2 : ℝ) ^ 36) * gsSqR B i ≤ (D_s0 i : ℝ) / (2 : ℝ) ^ 384 :=
      fun i hi => by rw [hDu_eq i hi]; exact hD_lo i hi
    have hD_hi' : ∀ i < m, (D_s0 i : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + 1 / (2 : ℝ) ^ 36) * gsSqR B i :=
      fun i hi => by rw [hDu_eq i hi]; exact hD_hi i hi
    have hr_pos : ∀ i < m, 0 < gsSqR B i := fun i _ => gsSqR_pos hdet i
    have hdet_ge1 : (1 : ℝ) ≤ ∏ i ∈ Finset.range m, gsSqR B i := prod_gsSqR_ge_one hdet hmk
    have hη0 : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ 36 := by positivity
    have hm1 : 1 ≤ m := le_trans (by decide : 1 ≤ 40) hm40
    obtain ⟨_, _, hlo32, hlt105, hlb, hub⟩ :=
      detSqFp32_sound_65 hm1 hη0 le_rfl hr_pos hdet_ge1 hD_posN hD_lo' hD_hi' hdet2m_le
    have hT_lt120 : certifiedTSq m 384 D_s0 < 2 ^ 120 :=
      certifiedTSq_lt_two_pow_120_of_le_65 hm1 hη0 le_rfl hr_pos hdet_ge1 hD_posN hD_hi' hdet2m_le
    have hdata : Step0HandoffData p k m detVal fullImage basis B D_s0 (1 / (2 : ℝ) ^ 36) sf :=
      { hm40 := hm40, hmk := hmk, hk1 := hk1, hk65 := hk65
        hB_lat := hlat, hB_det := hdet
        hB_orig := fun j hj c hc => (hBorig_eq j hj c hc).trans (hBmf j hj (Nat.lt_of_lt_of_le hj hmk) c hc)
        hB_gs := fun l hl => hB_gs l hl (Nat.lt_of_lt_of_le hl hmk)
        hB_row := fun r' hr' => hB_row r' hr' (Nat.lt_of_lt_of_le hr' hmk)
        hdet2m_le := hdet2m_le, hB_bmax := hB_bmax
        hsuf_prod := fun T hT => by
          dsimp only
          rw [Fin.prod_univ_eq_prod_range (f := fun x => 1 + Real.sqrt (gsSqR B x) / (Real.sqrt ((∏ i ∈ Finset.range m, gsSqR B i) ^ ((1 : ℝ) / (m : ℝ))) * T)),
              Fin.prod_univ_eq_prod_range (f := fun x => 1 + (((suffixBound10000Table.getD (m - x - 1) 60088 : Nat) : ℝ) / 10000 * (10065 / 10000 : ℝ)) / T)]
          exact hsuf_prod T hT
        hpref := hpref, hdet_lo := hlo32, hdet_hi := hlt105, hdet_m := hdet_eq
        hdet_lb := hlb, hdet_ub := hub
        hη_0 := hη0, hη_1 := le_rfl, hD_pos := hD_posN, hD_hi := hD_hi'
        hT_eq := hT_eq, hT_lt := hT_eq ▸ hT_lt120 }
    have hdet_split : detVal = (rdW sf (sb + 0)).toNat + (rdW sf (sb + 8)).toNat * 2 ^ 64 := by
      rw [← hdet_eq, getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one,
          show 64 * 1 = 64 by decide, Nat.mul_one]
    have hlo_w : rdW sf (sb + 0) = BitVec.ofNat 64 (detVal % 2 ^ 64) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_mod, hdet_split, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (rdW sf (sb + 0)).isLt]
    have hhi_w : rdW sf (sb + 8) = BitVec.ofNat 64 (detVal / 2 ^ 64) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, hdet_split, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 64),
          Nat.div_eq_of_lt (rdW sf (sb + 0)).isLt, Nat.zero_add,
          Nat.mod_eq_of_lt (rdW sf (sb + 8)).isLt]
    exact ⟨m, detVal, hx10f, hx11f, hm40, hmk, hlo32, hlt105, hlo_w, hhi_w, B, D_s0, 1 / (2 : ℝ) ^ 36, hdata, hD_lo'⟩

end Submission.Tower
