import Submission.Tower.FullStep1SuperMath
import Submission.Tower.FullBridgeCommon
import Submission.Math.SuperlatticeStep1
import Submission.Babai.InitMath

/-!
# Step 1 Superlattice Trial — Pure Math & Certified Bounds (`FullStep1Math`)

Pure mathematical foundation for `FullStep1Bridge.lean`:
1. **`Step0HandoffData` / `Step0HandoffValid`**: Minimal Step-0 handoff invariant depending
   strictly on `sb + [0, 16)`, `sb + OFF_B_ORIG + [0, 32*m*k)`, and `sb + OFF_T_SQ + [0, 16)`.
2. **`step1_lllMathParams_of_le`** & **`step1TrialMod_sub_step1Written`**.
3. **`steinitz_extend_unit_rows`** & **`prod_gsSqR_prefix_eq_of_psiInv`**.
4. **`bD_scale_prefix`**, **`gsSqQ_scale_prefix`**, & **`exp_bmaxLogBound_lt_bNum`**.
5. **`min_rk_dim_unit_r9`**: Certified 26-dimension (`40 ≤ m ≤ 65`) `min_rk ≥ 1 / 251` on
   unit-determinant `0.99-LLL` profiles (`r_min = 1/9`, Siegel `α = 136/100`).
6. **`computeSTopSqModel_rel_bounds`**, **`step1_hN_post_bound`** (`2^76 ≤ N_j < 2^104`),
   and **`step1_babai_slot_words_ok`** (`wordsPerVec B ≤ 8` Light / `10` Heavy for `s0 < 1.5`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Submission.Tower

open scoped BigOperators
open Real
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0 Submission.Babai Submission.Klein
open Submission.Math.ProthPrimes Submission.Math.SuperlatticeStep1
open Submission.Step0.UVecDim65Cert

-- =====================================================================
-- Section 1: Minimal Step-0 Handoff Predicate (`Step0HandoffValid`)
-- =====================================================================

/-- Exact Step-0 handoff invariant parameterized by `(B_act, D_s0, η_s0)`. Depends strictly on
`sb + [0, 16)`, `sb + OFF_B_ORIG + [0, 32*m*k)`, and `sb + OFF_T_SQ + [0, 16)`. -/
structure Step0HandoffData (p k m detSqFp32 : Nat) (image : Image) (basis : Basis k)
    (B_act : Fin k → Fin k → Int) (D_s0 : Nat → Nat) (η_s0 : ℝ) (s : State) : Prop where
  hm40    : 40 ≤ m
  hmk     : m ≤ k
  hk1     : 1 ≤ k
  hk65    : k ≤ 65
  hB_lat  : SameRowLat B_act (basisRows basis)
  hB_det  : (Matrix.of B_act).det ≠ 0
  hB_orig : let sb := (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
            ∀ j (hj : j < m) c (hc : c < k),
              getS s (sb + Submission.Tower.OFF_B_ORIG + 32 * (j * k + c)) 4 =
                B_act ⟨j, by omega⟩ ⟨c, hc⟩
  hB_gs   : ∀ l (hl : l < m), gsSqQ B_act l (by omega) ≤ (2 : ℚ) ^ 78
  hB_row  : ∀ r (hr : r < m), rowSqQ B_act r (by omega) ≤ (2 : ℚ) ^ 83
  hdet2m_le : (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ)) ≤ (65 : ℝ) * (2 : ℝ) ^ 66
  hB_bmax : let det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
            ∀ j < m, Real.sqrt (gsSqR B_act j) ≤
              Real.exp ((bmaxLogBound m : ℝ) / (SCALE : ℝ)) * Real.sqrt det2m
  hsuf_prod : ∀ T : ℝ, 0 < T →
            let det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
            (∏ j : Fin m, (1 + Real.sqrt (gsSqR B_act j.val) / (Real.sqrt det2m * T))) ≤
              ∏ j : Fin m, (1 + (((suffixBound10000Table.getD (m - j.val - 1) 60088 : Nat) : ℝ) / 10000 * (10065 / 10000 : ℝ)) / T)
  hpref   : let det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
            det2m ≤ (|(basis.det : ℝ)|) ^ ((2 : ℝ) / (k : ℝ))
  hdet_lo : 2 ^ 32 ≤ detSqFp32
  hdet_hi : detSqFp32 < 2 ^ 105
  hdet_m  : getU s (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 2 = detSqFp32
  hdet_lb : (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ)) * (2 : ℝ) ^ 32 <
              ((detSqFp32 + 1 : Nat) : ℝ)
  hdet_ub : (detSqFp32 : ℝ) ≤ (10001 / 10000 : ℝ) *
              (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ)) * (2 : ℝ) ^ 32
  hη_0    : 0 ≤ η_s0
  hη_1    : η_s0 ≤ 1 / (2 : ℝ) ^ 36
  hD_pos  : ∀ i < m, 0 < D_s0 i
  hD_hi   : ∀ i < m, (D_s0 i : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + η_s0) * gsSqR B_act i
  hT_eq   : getU s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 +
              Submission.Tower.OFF_T_SQ) 2 = certifiedTSq m 384 D_s0
  hT_lt   : getU s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 +
              Submission.Tower.OFF_T_SQ) 2 < 2 ^ 120

/-- Existential Step-0 handoff invariant (`State → Prop`). -/
def Step0HandoffValid (p k m detSqFp32 : Nat) (image : Image) (basis : Basis k)
    (s : State) : Prop :=
  ∃ (B_act : Fin k → Fin k → Int) (D_s0 : Nat → Nat) (η_s0 : ℝ),
    Step0HandoffData p k m detSqFp32 image basis B_act D_s0 η_s0 s

theorem step0HandoffValid_congr {p k m detSqFp32 : Nat} {image : Image} {basis : Basis k}
    {s s' : State}
    (hEq : ∀ a,
      InRange a (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
        ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + 16) ∨
      InRange a ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + Submission.Tower.OFF_B_ORIG)
        ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + Submission.Tower.OFF_B_ORIG + 32 * m * k) ∨
      InRange a ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + Submission.Tower.OFF_T_SQ)
        ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + Submission.Tower.OFF_T_SQ + 16) →
      rdW s' a = rdW s a)
    (hV : Step0HandoffValid p k m detSqFp32 image basis s) :
    Step0HandoffValid p k m detSqFp32 image basis s' := by
  obtain ⟨B_act, D_s0, η_s0, h⟩ := hV
  refine ⟨B_act, D_s0, η_s0, {
    hm40 := h.hm40, hmk := h.hmk, hk1 := h.hk1, hk65 := h.hk65
    hB_lat := h.hB_lat, hB_det := h.hB_det
    hB_orig := fun j hj c hc => (getS_congr fun w hw => hEq _ (Or.inr (Or.inl ⟨by omega, by
      have hjc : j * k + c < m * k := by
        have h1 : (j + 1) * k ≤ m * k := Nat.mul_le_mul_right k hj
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have h32 : 32 * (j * k + c) + 8 * w < 32 * m * k := by
        rw [Nat.mul_assoc]; omega
      omega⟩))).trans (h.hB_orig j hj c hc)
    hB_gs := h.hB_gs, hB_row := h.hB_row, hdet2m_le := h.hdet2m_le, hB_bmax := h.hB_bmax, hsuf_prod := h.hsuf_prod, hpref := h.hpref
    hdet_lo := h.hdet_lo, hdet_hi := h.hdet_hi
    hdet_m := (getU_congr fun w hw => hEq _ (Or.inl ⟨by omega, by omega⟩)).trans h.hdet_m
    hdet_lb := h.hdet_lb, hdet_ub := h.hdet_ub
    hη_0 := h.hη_0, hη_1 := h.hη_1, hD_pos := h.hD_pos, hD_hi := h.hD_hi
    hT_eq := (getU_congr fun w hw => hEq _ (Or.inr (Or.inr ⟨by omega, by omega⟩))).trans h.hT_eq
    hT_lt := by
      have heq : getU s' ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + Submission.Tower.OFF_T_SQ) 2 =
          getU s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + Submission.Tower.OFF_T_SQ) 2 :=
        getU_congr fun w hw => hEq ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 +
          Submission.Tower.OFF_T_SQ + 8 * w) (Or.inr (Or.inr ⟨by omega, by omega⟩))
      rw [heq]; exact h.hT_lt
  }⟩

-- =====================================================================
-- Section 2: Generalized `step1_lllMathParams_of_le` & Frame Subset
-- =====================================================================

theorem step1_lllMathParams_of_le {k m sp p : Nat} {B_init : Fin k → Fin k → Int} {M_sq : ℚ}
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hm_k : m ≤ k) (hsp : sp ≤ 139)
    (hM_nn : 0 ≤ M_sq) (hM_le : M_sq ≤ (65 : ℚ) * (2 : ℚ) ^ (2 * sp + 80)) :
    LLLMathParams m 0 m (2 * sp) 1 p B_init M_sq ((2 : ℚ) ^ 60) 1 1 (fun _ => 1) := by
  have base := step1_lllMathParams (k := k) (m := m) (sp := sp) (p := p) (B_init := B_init) hk1 hk65 hm_k hsp
  exact {
    hk1 := base.hk1, hk65 := base.hk65, hlo_hi := base.hlo_hi, hhi_m := base.hhi_m, hm_k := base.hm_k
    hsh2 := base.hsh2, htp := base.htp, htp_lo := base.htp_lo
    hM_nn := hM_nn
    hM_S1 := by
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (2 * sp) := by positivity
      calc (65 : ℚ) * M_sq / (2 : ℚ) ^ (2 * sp)
          ≤ (65 : ℚ) * ((65 : ℚ) * (2 : ℚ) ^ (2 * sp + 80)) / (2 : ℚ) ^ (2 * sp) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (by norm_num)) hpos.le
        _ = (65 : ℚ) * 65 * (2 : ℚ) ^ 80 * ((2 : ℚ) ^ (2 * sp) / (2 : ℚ) ^ (2 * sp)) := by
            rw [pow_add]; ring
        _ = (65 : ℚ) * 65 * (2 : ℚ) ^ 80 := by rw [div_self hpos.ne', mul_one]
        _ ≤ ((2 : ℚ) ^ 60) ^ 2 := by norm_num
    hM_190 := by
      have hpow : (2 : ℚ) ^ (2 * sp + 80) ≤ (2 : ℚ) ^ 358 :=
        pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
      calc (65 : ℚ) * M_sq ≤ (65 : ℚ) * ((65 : ℚ) * (2 : ℚ) ^ (2 * sp + 80)) :=
            mul_le_mul_of_nonneg_left hM_le (by norm_num)
        _ ≤ (65 : ℚ) * ((65 : ℚ) * (2 : ℚ) ^ 358) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by norm_num)) (by norm_num)
        _ ≤ (2 : ℚ) ^ 7 * ((2 : ℚ) ^ 7 * (2 : ℚ) ^ 358) :=
            mul_le_mul (by norm_num) (mul_le_mul (by norm_num) (le_refl _) (by positivity) (by positivity)) (by positivity) (by positivity)
        _ = (2 : ℚ) ^ 372 := by rw [← pow_add, ← pow_add]
        _ ≤ (2 : ℚ) ^ 380 := pow_le_pow_right₀ (by norm_num) (by decide)
        _ = ((2 : ℚ) ^ 190) ^ 2 := by rw [← pow_mul]
    hS1_ge := base.hS1_ge, hS1_le := base.hS1_le
    hGsq_ge := base.hGsq_ge, hGsq_le := base.hGsq_le, hGsq_sq := base.hGsq_sq
    hG_const := base.hG_const, hP_unred := base.hP_unred, hS1_sr := base.hS1_sr
    hlo_gap := fun hlo0 _ => absurd hlo0 (Nat.not_lt_zero _)
    hsh2_0 := fun h => absurd h (by decide)
  }

theorem step1TrialMod_sub_step1Written {sb k m outPtr a : Nat} (hm_k : m ≤ k) (hk65 : k ≤ 65)
    (h : Step1TrialMod sb k m outPtr a) : Step1Written sb outPtr k a := by
  have hm65 : m ≤ 65 := by omega
  change InRange a (sb + 0x0C0000) (sb + 0x0C0000 + 184) ∨
    LLLRangeMod sb k 0 m 1 a ∨ Step1ExportMod sb m a ∨
    InRange a (sb + 0x0B0000 - 8) (sb + 0x0B0000 + 1920) ∨
    InRange a outPtr (outPtr + 8 * k) at h
  change InRange a (sb + 0x100) (sb + 0x030000) ∨
    InRange a (sb + 0x052000) (sb + 0x400000) ∨
    InRange a (sb + 0x440000) (sb + 0x45C000 + 0x4000) ∨
    InRange a (sb + 0x464020) (sb + 0x464020 + 2080) ∨
    InRange a (sb + 0x464870) (sb + 0x464870 + 8) ∨
    InRange a outPtr (outPtr + 8 * k)
  rcases h with h1 | h2 | h3 | h4 | h5
  · exact Or.inr (Or.inl ⟨by unfold InRange at h1; omega, by unfold InRange at h1; omega⟩)
  · unfold LLLRangeMod LLLBodyMod CholMod LovTestMod at h2
    rcases h2 with h | h | h | ⟨i, _, him, hi⟩
    · unfold Submission.Step0.OFF_S0_STK at h; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · unfold Submission.Step0.OFF_R_ROW Submission.Step0.OFF_MU Submission.Step0.OFF_DIVTMP at h
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · unfold fpSlotAddr Submission.Step0.OFF_FP_TB Submission.Step0.OFF_DIVTMP at h
      rcases h with h | h
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inl ⟨by omega, by omega⟩
    · have hik : i * k + k ≤ 65 * 65 := by
        have := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      rcases hi with h | h | ⟨_, h⟩
      · unfold SizeRedMod at h
        rcases h with h | h | h | h | h | ⟨_, h⟩
        · unfold Submission.Step0.OFF_DIVTMP at h; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · unfold fpSlotAddr Submission.Step0.OFF_FP_TB at h; exact Or.inl ⟨by omega, by omega⟩
        · unfold Submission.Step0.OFF_BTMP at h; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · unfold bEntryAddr Submission.Step0.OFF_PB0 at h; exact Or.inl ⟨by omega, by omega⟩
        · unfold Submission.Step0.OFF_MU_ROW at h; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · unfold psiEntryAddr Submission.Step0.OFF_PSI_ARR at h
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · unfold StoreRowMod at h
        rcases h with h | ⟨j, hji, hj⟩ | h
        · unfold Submission.Step0.OFF_DIVTMP at h; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · unfold muTriAddr Submission.Step0.OFF_MU at hj
          have htri : i * (i - 1) / 2 + j < 2080 := by
            have := Nat.mul_le_mul (show i ≤ 64 by omega) (show i - 1 ≤ 63 by omega); omega
          exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · unfold dEntryAddr Submission.Step0.OFF_D at h; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · unfold SwapRowsMod at h
        rcases h with h | h | ⟨_, h | h⟩
        · unfold bEntryAddr Submission.Step0.OFF_PB0 at h
          have : (i - 1) * k + k ≤ i * k + k := by
            exact Nat.add_le_add_right (Nat.mul_le_mul_right k (Nat.sub_le i 1)) k
          exact Or.inl ⟨by omega, by omega⟩
        · unfold bEntryAddr Submission.Step0.OFF_PB0 at h; exact Or.inl ⟨by omega, by omega⟩
        · unfold psiEntryAddr Submission.Step0.OFF_PSI_ARR at h
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
        · unfold psiEntryAddr Submission.Step0.OFF_PSI_ARR at h
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · unfold Step1ExportMod Submission.Step0.OFF_S0_STK Submission.Step0.OFF_DIVTMP
      Submission.Step0.OFF_M_KLEIN Submission.Step0.OFF_MU_BABAI Submission.Step0.OFF_D_BABAI
      Submission.Step0.OFF_D_BABAI_SHIFT Submission.Step0.OFF_KLEIN_PARAMS at h3
    rcases h3 with h | h | h | h | h | h | h
    · unfold InRange at h ⊢; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · unfold InRange at h ⊢; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · have htri : kleinTriWords m ≤ 2080 := by
        unfold kleinTriWords; have := Nat.mul_le_mul hm65 (Nat.sub_le_sub_right hm65 1); omega
      unfold InRange at h ⊢; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · have hmm : m * m ≤ 4225 := Nat.mul_le_mul hm65 hm65
      unfold InRange at h ⊢; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · unfold InRange at h ⊢; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · unfold InRange at h ⊢; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · unfold InRange at h4 ⊢; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))

-- =====================================================================
-- Section 4: `bmaxLogBound` Cert
-- =====================================================================

/-- Pure `Nat` numerator of `expUpperQ (a / d) n` over common denominator `n! * d^n * n`. -/
private def expUpperNat8 (a d : Nat) : Nat :=
  let fn := Nat.factorial 8
  (∑ k ∈ Finset.range 8, a ^ k * d ^ (8 - k) * (fn / Nat.factorial k) * 8) + a ^ 8 * 9

private theorem expUpperNat8_eq (a d : Nat) (hd : 0 < d) :
    ((expUpperNat8 a d : Nat) : ℚ) / ((Nat.factorial 8 * d ^ 8 * 8 : Nat) : ℚ) =
      expUpperQ ((a : ℚ) / (d : ℚ)) 8 := by
  unfold expUpperNat8 expUpperQ
  have hne_d : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  simp only [expLowerQ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial]
  push_cast
  field_simp [hne_d]
  ring

private def checkBmaxNat (m : Nat) : Bool :=
  let d := 2 * SCALE
  let num := expUpperNat8 (bmaxLogBound m) d
  let den := Nat.factorial 8 * d ^ 8 * 8
  decide (num * num * 10000 < (dimEntry m).bNum * den * den)

private theorem checkBmaxNat_all :
    (List.range 26).all (fun i => checkBmaxNat (40 + i)) = true := by decide

/-- Kernel-certified bound: `exp(bmaxLogBound m / 10^12) < (dimEntry m).bNum / 10000` for ALL
`40 ≤ m ≤ 65` (max ratio `0.99999694`). -/
theorem exp_bmaxLogBound_lt_bNum {m : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65) :
    Real.exp ((bmaxLogBound m : ℝ) / (SCALE : ℝ)) < ((dimEntry m).bNum : ℝ) / 10000 := by
  have hi : m - 40 ∈ List.range 26 := List.mem_range.mpr (by omega)
  have hchk := List.all_eq_true.mp checkBmaxNat_all (m - 40) hi
  rw [show 40 + (m - 40) = m by omega] at hchk
  unfold checkBmaxNat at hchk
  set d := 2 * SCALE
  set x : ℚ := (bmaxLogBound m : ℚ) / (d : ℚ)
  have hd_pos : 0 < d := by unfold d SCALE; decide
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  have hx1 : x ≤ 1 := by
    have hb := List.all_eq_true.mp
      (by decide : (List.range 26).all (fun i => decide (bmaxLogBound (40 + i) ≤ 2 * SCALE)) = true)
      (m - 40) hi
    rw [show 40 + (m - 40) = m by omega] at hb
    dsimp only [x]; rw [div_le_one (by exact_mod_cast hd_pos)]
    exact_mod_cast of_decide_eq_true hb
  have hexp := exp_le_expUpperQ hx0 hx1 (n := 8) (by decide)
  have hsq : Real.exp ((bmaxLogBound m : ℝ) / (SCALE : ℝ)) = Real.exp (x : ℝ) * Real.exp (x : ℝ) := by
    rw [← Real.exp_add]; congr 1; dsimp only [x, d]; push_cast; ring
  have hnat : expUpperNat8 (bmaxLogBound m) d * expUpperNat8 (bmaxLogBound m) d * 10000 <
      (dimEntry m).bNum * (Nat.factorial 8 * d ^ 8 * 8) * (Nat.factorial 8 * d ^ 8 * 8) :=
    of_decide_eq_true hchk
  have hltQ : expUpperQ x 8 * expUpperQ x 8 < ((dimEntry m).bNum : ℚ) / 10000 := by
    have heq := expUpperNat8_eq (bmaxLogBound m) d hd_pos
    change expUpperNat8 (bmaxLogBound m) d / _ = expUpperQ x 8 at heq
    rw [← heq]
    set den : ℚ := ((Nat.factorial 8 * d ^ 8 * 8 : Nat) : ℚ)
    have hden_pos : 0 < den := by dsimp only [den]; positivity
    have hR : ((expUpperNat8 (bmaxLogBound m) d : Nat) : ℚ) * ((expUpperNat8 (bmaxLogBound m) d : Nat) : ℚ) * 10000 <
        ((dimEntry m).bNum : ℚ) * den * den := by
      have hcast : ((expUpperNat8 (bmaxLogBound m) d * expUpperNat8 (bmaxLogBound m) d * 10000 : Nat) : ℚ) <
          (((dimEntry m).bNum * (Nat.factorial 8 * d ^ 8 * 8) * (Nat.factorial 8 * d ^ 8 * 8) : Nat) : ℚ) := by
        exact_mod_cast hnat
      simpa only [den, Nat.cast_mul, Nat.cast_ofNat] using hcast
    rw [div_mul_div_comm, div_lt_div_iff₀ (mul_pos hden_pos hden_pos) (by norm_num)]
    linarith
  have hltR : (expUpperQ x 8 : ℝ) * (expUpperQ x 8 : ℝ) < ((dimEntry m).bNum : ℝ) / 10000 := by
    have h := Rat.cast_lt (K := ℝ).mpr hltQ
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h
  rw [hsq]
  exact lt_of_le_of_lt (mul_le_mul hexp hexp (Real.exp_pos _).le (le_trans (Real.exp_pos _).le hexp)) hltR

-- =====================================================================
-- Section 5: Certified `min_rk` for Unit-Det `0.99-LLL` (`r_min = 1/9`)
-- =====================================================================

private def checkMinRkGoU (bNum bDen lbDen : Nat) : Nat → Nat → Nat → Bool
  | 0, num, den => num < den
  | rem + 1, num, den =>
    let d := rem
    let tNum := 136 ^ d
    let tDen := 100 ^ d * lbDen ^ 2
    if bNum ^ 2 * tDen ≤ tNum * bDen ^ 2 then
      checkMinRkGoU bNum bDen lbDen rem (num * bNum ^ 2) (den * bDen ^ 2)
    else
      checkMinRkGoU bNum bDen lbDen rem (num * tNum) (den * tDen)

private def checkMinRkStepU (k bNum bDen lbDen m : Nat) : Bool :=
  if 81 * 136 ^ m ≤ 100 ^ m * lbDen ^ 2 then true
  else
    let initNum : Nat := 2 ^ 286 * (bNum ^ 2) ^ (k - 1 - m)
    let initDen : Nat := (bDen ^ 2) ^ (k - 1 - m)
    checkMinRkGoU bNum bDen lbDen (m + 1) initNum initDen

private theorem checkMinRkGoU_sound (bNum bDen lbDen : Nat)
    (hbD : 0 < bDen) (hlbD : 0 < lbDen) :
    ∀ rem num den, 0 < den →
      checkMinRkGoU bNum bDen lbDen rem num den = true →
      ((num : ℝ) / (den : ℝ)) *
        (∏ d ∈ Finset.range rem,
          min (((bNum : ℝ) / (bDen : ℝ)) ^ 2)
            ((136 / 100 : ℝ) ^ d * ((1 : ℝ) / (lbDen : ℝ)) ^ 2)) < 1 := by
  intro rem; induction rem with
  | zero =>
    intro num den hden hgo
    simp only [checkMinRkGoU, decide_eq_true_eq] at hgo
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]
    exact (div_lt_one (by exact_mod_cast hden)).mpr (by exact_mod_cast hgo)
  | succ rem ih =>
    intro num den hden hgo
    unfold checkMinRkGoU at hgo; dsimp only at hgo
    rw [Finset.prod_range_succ]
    have hprod_nn : 0 ≤ ∏ d ∈ Finset.range rem,
        min (((bNum : ℝ) / (bDen : ℝ)) ^ 2) ((136 / 100 : ℝ) ^ d * ((1 : ℝ) / (lbDen : ℝ)) ^ 2) :=
      Finset.prod_nonneg fun _ _ => le_min (sq_nonneg _) (by positivity)
    split_ifs at hgo with hcmp
    · have hih := ih (num * bNum ^ 2) (den * bDen ^ 2) (Nat.mul_pos hden (pow_pos hbD 2)) hgo
      have hrew : ((num : ℝ) / (den : ℝ)) * (((bNum : ℝ) / (bDen : ℝ)) ^ 2) =
          (((num * bNum ^ 2 : Nat) : ℝ) / ((den * bDen ^ 2 : Nat) : ℝ)) := by
        push_cast; rw [div_pow, div_mul_div_comm]
      calc _ ≤ ((num : ℝ) / (den : ℝ)) * ((∏ d ∈ Finset.range rem, _) * (((bNum : ℝ) / (bDen : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hprod_nn) (by positivity)
        _ = (((num * bNum ^ 2 : Nat) : ℝ) / ((den * bDen ^ 2 : Nat) : ℝ)) * (∏ d ∈ Finset.range rem, _) := by
            rw [← hrew]; ring
        _ < 1 := hih
    · have hih := ih (num * 136 ^ rem) (den * (100 ^ rem * lbDen ^ 2))
        (Nat.mul_pos hden (Nat.mul_pos (pow_pos (by decide) rem) (pow_pos hlbD 2))) hgo
      have hrew : ((num : ℝ) / (den : ℝ)) * ((136 / 100 : ℝ) ^ rem * ((1 : ℝ) / (lbDen : ℝ)) ^ 2) =
          (((num * 136 ^ rem : Nat) : ℝ) / ((den * (100 ^ rem * lbDen ^ 2) : Nat) : ℝ)) := by
        push_cast; rw [div_pow, div_pow, one_pow, div_mul_div_comm, div_mul_div_comm]; ring
      calc _ ≤ ((num : ℝ) / (den : ℝ)) * ((∏ d ∈ Finset.range rem, _) * ((136 / 100 : ℝ) ^ rem * ((1 : ℝ) / (lbDen : ℝ)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hprod_nn) (by positivity)
        _ = (((num * 136 ^ rem : Nat) : ℝ) / ((den * (100 ^ rem * lbDen ^ 2) : Nat) : ℝ)) * (∏ d ∈ Finset.range rem, _) := by
            rw [← hrew]; ring
        _ < 1 := hih

private theorem dimTable_super_r9_ok :
    (List.range 26).all (fun i =>
      let m := 40 + i
      (List.range m).all (checkMinRkStepU m (dimEntry m).bNum 10000 1240)) = true := by
  decide

/-- Certified 26-dimension (`40 ≤ m ≤ 65`) superlattice `min_rk` lower bound (`∏ r_i = 1 / pv`,
`pv < 2^143`, `r_min = 1/9`, Siegel `α = 136/100`): every normalized GSO length satisfies `ρ_j ≥ 1 / 1240`. -/
theorem min_rk_dim_super_r9 {m pv : Nat} (hm40 : 40 ≤ m) (hm65 : m ≤ 65)
    (hp_pos : 0 < pv) (hp_lt : pv < 2 ^ 143)
    (r : Fin m → ℝ) (hr_pos : ∀ i, 0 < r i)
    (hdet : (∏ i : Fin m, r i) = 1 / (pv : ℝ))
    (hub : ∀ i : Fin m, r i ≤ ((dimEntry m).bNum : ℝ) / 10000)
    (hr0 : (1 : ℝ) / 9 ≤ r ⟨0, by omega⟩)
    (hsiegel : ∀ i j : Fin m, i ≤ j → (100 / 136 : ℝ) ^ (j.val - i.val) * (r i) ^ 2 ≤ (r j) ^ 2) :
    ∀ j : Fin m, (1 : ℝ) / 1240 ≤ r j := by
  have hbN_pos : 0 < (dimEntry m).bNum := by
    have h := List.all_eq_true.mp
      (by decide : (List.range 26).all (fun i => decide (0 < (dimEntry (40 + i)).bNum)) = true)
      (m - 40) (List.mem_range.mpr (by omega))
    rw [show 40 + (m - 40) = m by omega] at h
    exact of_decide_eq_true h
  refine min_rk_det_lll_bound (by omega) r hr_pos (p := (pv : ℝ)) (by exact_mod_cast hp_pos)
    (div_pos (by exact_mod_cast hbN_pos) (by norm_num))
    (by norm_num) (by norm_num) hdet hub hr0 hsiegel fun j => ?_
  have hi := List.all_eq_true.mp dimTable_super_r9_ok (m - 40) (List.mem_range.mpr (by omega))
  rw [show 40 + (m - 40) = m by omega] at hi
  have hchk := List.all_eq_true.mp hi j.val (List.mem_range.mpr j.isLt)
  unfold checkMinRkStepU at hchk; dsimp only at hchk
  split_ifs at hchk with hfwd
  · left
    have hnatR : ((81 * 136 ^ j.val : Nat) : ℝ) ≤ ((100 ^ j.val * 1240 ^ 2 : Nat) : ℝ) := by exact_mod_cast hfwd
    push_cast at hnatR
    rw [div_pow, div_pow, div_pow, one_pow, div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · right
    have hgo := checkMinRkGoU_sound (dimEntry m).bNum 10000 1240 (by decide) (by decide) (j.val + 1)
      (2 ^ 286 * ((dimEntry m).bNum ^ 2) ^ (m - 1 - j.val)) ((10000 ^ 2) ^ (m - 1 - j.val))
      (pow_pos (by decide) _) hchk
    have hprod_bij :
        (∏ t ∈ Finset.Iic j,
          min ((((dimEntry m).bNum : ℝ) / 10000) ^ 2) ((136 / 100 : ℝ) ^ (j.val - t.val) * ((1 : ℝ) / 1240) ^ 2)) =
        ∏ d ∈ Finset.range (j.val + 1),
          min ((((dimEntry m).bNum : ℝ) / 10000) ^ 2) ((136 / 100 : ℝ) ^ d * ((1 : ℝ) / 1240) ^ 2) := by
      refine Finset.prod_bij (fun t _ => j.val - t.val) ?_ ?_ ?_ ?_
      · intro t ht; exact Finset.mem_range.mpr (by have : t.val ≤ j.val := Fin.le_def.mp (Finset.mem_Iic.mp ht); omega)
      · intro t1 h1 t2 h2 heq
        have : t1.val ≤ j.val := Fin.le_def.mp (Finset.mem_Iic.mp h1)
        have : t2.val ≤ j.val := Fin.le_def.mp (Finset.mem_Iic.mp h2)
        exact Fin.ext (by omega)
      · intro d hd
        have : d ≤ j.val := by have := Finset.mem_range.mp hd; omega
        exact ⟨⟨j.val - d, by omega⟩, Finset.mem_Iic.mpr (by show j.val - d ≤ j.val; omega), by dsimp only; omega⟩
      · intro _ _; rfl
    have hinit :
        ((2 ^ 286 * ((dimEntry m).bNum ^ 2) ^ (m - 1 - j.val) : Nat) : ℝ) / (((10000 ^ 2) ^ (m - 1 - j.val) : Nat) : ℝ) =
        (2 : ℝ) ^ 286 * ((((dimEntry m).bNum : ℝ) / 10000) ^ 2) ^ (m - 1 - j.val) := by
      push_cast; rw [mul_div_assoc, ← div_pow]; congr 2; ring
    have hp_sq_le : (pv : ℝ) ^ 2 ≤ (2 : ℝ) ^ 286 := by
      calc (pv : ℝ) ^ 2 ≤ ((2 : ℝ) ^ 143) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp_lt.le) 2
        _ = (2 : ℝ) ^ 286 := by rw [← pow_mul]
    have hprod_nn : 0 ≤ ∏ d ∈ Finset.range (j.val + 1),
        min ((((dimEntry m).bNum : ℝ) / 10000) ^ 2) ((136 / 100 : ℝ) ^ d * ((1 : ℝ) / 1240) ^ 2) :=
      Finset.prod_nonneg fun _ _ => le_min (sq_nonneg _) (by positivity)
    have hgo' : (2 : ℝ) ^ 286 * ((((dimEntry m).bNum : ℝ) / 10000) ^ 2) ^ (m - 1 - j.val) *
        (∏ d ∈ Finset.range (j.val + 1),
          min ((((dimEntry m).bNum : ℝ) / 10000) ^ 2) ((136 / 100 : ℝ) ^ d * ((1 : ℝ) / 1240) ^ 2)) < 1 := by
      rw [← hinit]; exact hgo
    rw [hprod_bij]
    calc _ = (pv : ℝ) ^ 2 * ((((dimEntry m).bNum : ℝ) / 10000) ^ 2) ^ (m - 1 - j.val) *
          (∏ d ∈ Finset.range (j.val + 1), _) := by ring
      _ ≤ (2 : ℝ) ^ 286 * ((((dimEntry m).bNum : ℝ) / 10000) ^ 2) ^ (m - 1 - j.val) *
          (∏ d ∈ Finset.range (j.val + 1), _) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp_sq_le (by positivity)) hprod_nn
      _ < 1 := hgo'

-- =====================================================================
-- Section 6: `computeSTopSqModel` Two-Sided Bounds
-- =====================================================================

private theorem nat_div_rel_bounds {a b : Nat} (hb : 0 < b) {x : ℝ} (hlo : x = (a : ℝ) / (b : ℝ)) :
    x - 1 < ((a / b : Nat) : ℝ) ∧ ((a / b : Nat) : ℝ) ≤ x := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [hlo]
  constructor
  · have hdm := Nat.div_add_mod a b
    have hrm := Nat.mod_lt a hb
    have hlt : a < (a / b + 1) * b := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / b) b]; omega
    have hR : (a : ℝ) / (b : ℝ) < ((a / b : Nat) : ℝ) + 1 := by
      rw [div_lt_iff₀ hbR]; exact_mod_cast hlt
    linarith
  · rw [le_div_iff₀ hbR]; exact_mod_cast Nat.div_mul_le_self a b

/-- Two-sided relative error bounds on `computeSTopSqModel` (`±0.001` around `128 * (p/2^sp)^2 * s0^2 * det2m * 2^32`). -/
theorem computeSTopSqModel_rel_bounds {pv sp s0Fp32 detSqFp32 : Nat} {det2m : ℝ}
    (hp_lo : 2 ^ (sp + 3) ≤ pv) (_hp_hi : pv < 2 ^ (sp + 4))
    (hs_lo : 2 ^ 32 ≤ s0Fp32) (_hs_hi : s0Fp32 < 2 ^ 33)
    (hd_lo : 2 ^ 32 ≤ detSqFp32) (hdet_pos : 0 < det2m)
    (hd_lb : det2m * (2 : ℝ) ^ 32 < ((detSqFp32 + 1 : Nat) : ℝ))
    (hd_ub : (detSqFp32 : ℝ) ≤ (10001 / 10000 : ℝ) * det2m * (2 : ℝ) ^ 32) :
    let pFp32 := (pv * 2 ^ 32) / 2 ^ sp
    let sTop := computeSTopSqModel pFp32 s0Fp32 detSqFp32
    let exact := 128 * ((pv : ℝ) / (2 : ℝ) ^ sp) ^ 2 * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * det2m * (2 : ℝ) ^ 32
    (999 / 1000 : ℝ) * exact ≤ (sTop : ℝ) ∧ (sTop : ℝ) ≤ (1001 / 1000 : ℝ) * exact := by
  intro pFp32 sTop exact
  have h2sp : (0 : ℝ) < (2 : ℝ) ^ sp := by positivity
  have h232 : (0 : ℝ) < (2 : ℝ) ^ 32 := by positivity
  have hp_r : (8 : ℝ) ≤ (pv : ℝ) / (2 : ℝ) ^ sp := by
    rw [le_div_iff₀ h2sp]
    have h1 : (2 ^ (sp + 3) : Nat) = 8 * 2 ^ sp := by rw [Nat.pow_add]; ring
    exact_mod_cast (h1 ▸ hp_lo)
  have hpFp_lo : (2 ^ 35 : Nat) ≤ pFp32 := by
    dsimp only [pFp32]; rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
    have h1 : 2 ^ 35 * 2 ^ sp = 2 ^ (sp + 3) * 2 ^ 32 := by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    rw [h1]; exact Nat.mul_le_mul_right _ hp_lo
  have hpFp_rel : (1 - (1 : ℝ) / 2 ^ 35) * ((pv : ℝ) / (2 : ℝ) ^ sp) * (2 : ℝ) ^ 32 ≤ (pFp32 : ℝ) ∧
      (pFp32 : ℝ) ≤ ((pv : ℝ) / (2 : ℝ) ^ sp) * (2 : ℝ) ^ 32 := by
    have hb := nat_div_rel_bounds (a := pv * 2 ^ 32) (b := 2 ^ sp) (Nat.pow_pos (by decide))
      (x := ((pv : ℝ) / (2 : ℝ) ^ sp) * (2 : ℝ) ^ 32) (by push_cast; ring)
    refine ⟨?_, hb.2⟩
    have hge35 : (2 : ℝ) ^ 35 ≤ (pFp32 : ℝ) := by exact_mod_cast hpFp_lo
    have h1 : (1 : ℝ) ≤ ((1 : ℝ) / 2 ^ 35) * (((pv : ℝ) / (2 : ℝ) ^ sp) * (2 : ℝ) ^ 32) := by
      have hge := hge35.trans hb.2
      have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ 35)
      linarith [show ((1 : ℝ) / 2 ^ 35) * (2 : ℝ) ^ 35 = 1 by norm_num]
    have hsub : (1 - (1 : ℝ) / 2 ^ 35) * (((pv : ℝ) / (2 : ℝ) ^ sp) * (2 : ℝ) ^ 32) =
        ((pv : ℝ) / (2 : ℝ) ^ sp) * (2 : ℝ) ^ 32 -
          ((1 : ℝ) / 2 ^ 35) * (((pv : ℝ) / (2 : ℝ) ^ sp) * (2 : ℝ) ^ 32) := by ring
    change ((pv : ℝ) / (2 : ℝ) ^ sp) * (2 : ℝ) ^ 32 - 1 < (pFp32 : ℝ) ∧ _ at hb
    linarith only [hb.1, h1, hsub]
  set p2 := (pFp32 * pFp32) / 2 ^ 32
  set s0sq := (s0Fp32 * s0Fp32) / 2 ^ 32
  set f := ((128 * p2) * s0sq) / 2 ^ 32
  have hp2_lo : 2 ^ 38 ≤ p2 := by
    dsimp only [p2]; rw [Nat.le_div_iff_mul_le (by decide)]
    exact le_trans (by decide : 2 ^ 38 * 2 ^ 32 ≤ 2 ^ 35 * 2 ^ 35) (Nat.mul_le_mul hpFp_lo hpFp_lo)
  have hs0sq_lo : 2 ^ 32 ≤ s0sq := by
    dsimp only [s0sq]; rw [Nat.le_div_iff_mul_le (by decide)]; exact Nat.mul_le_mul hs_lo hs_lo
  have hf_lo : 2 ^ 45 ≤ f := by
    dsimp only [f]; rw [Nat.le_div_iff_mul_le (by decide)]
    exact le_trans (by decide : 2 ^ 45 * 2 ^ 32 ≤ 128 * 2 ^ 38 * 2 ^ 32)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 128 hp2_lo) hs0sq_lo)
  have hdiv_lo : ∀ a : Nat, 2 ^ 32 ≤ a / 2 ^ 32 →
      (1 - (1 : ℝ) / 2 ^ 32) * ((a : ℝ) / (2 : ℝ) ^ 32) ≤ ((a / 2 ^ 32 : Nat) : ℝ) := by
    intro a hge
    have h1 := nat_div_rel_bounds (a := a) (b := 2 ^ 32) (by decide) (x := (a : ℝ) / (2 : ℝ) ^ 32) (by norm_num)
    have hgeR : (2 : ℝ) ^ 32 ≤ ((a / 2 ^ 32 : Nat) : ℝ) := by exact_mod_cast hge
    have hq : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ 32) * ((a / 2 ^ 32 : Nat) : ℝ) := by
      have : (2 : ℝ) ^ 32 * (1 / (2 : ℝ) ^ 32) = 1 := by norm_num
      nlinarith
    have hq2 : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ 32) * ((a : ℝ) / (2 : ℝ) ^ 32) :=
      hq.trans (mul_le_mul_of_nonneg_left h1.2 (by positivity))
    linarith [h1.1, hq2]
  have hdiv_hi : ∀ a : Nat, ((a / 2 ^ 32 : Nat) : ℝ) ≤ (a : ℝ) / (2 : ℝ) ^ 32 := fun a =>
    (nat_div_rel_bounds (a := a) (b := 2 ^ 32) (by decide) (x := (a : ℝ) / (2 : ℝ) ^ 32) (by norm_num)).2
  have hp2_b : (1 - (1 : ℝ) / 2 ^ 32) * (((pFp32 * pFp32 : Nat) : ℝ) / (2 : ℝ) ^ 32) ≤ (p2 : ℝ) ∧
      (p2 : ℝ) ≤ ((pFp32 * pFp32 : Nat) : ℝ) / (2 : ℝ) ^ 32 :=
    ⟨hdiv_lo (pFp32 * pFp32) (le_trans (by decide) hp2_lo), hdiv_hi (pFp32 * pFp32)⟩
  have hs0sq_b : (1 - (1 : ℝ) / 2 ^ 32) * (((s0Fp32 * s0Fp32 : Nat) : ℝ) / (2 : ℝ) ^ 32) ≤ (s0sq : ℝ) ∧
      (s0sq : ℝ) ≤ ((s0Fp32 * s0Fp32 : Nat) : ℝ) / (2 : ℝ) ^ 32 :=
    ⟨hdiv_lo (s0Fp32 * s0Fp32) hs0sq_lo, hdiv_hi (s0Fp32 * s0Fp32)⟩
  have hf_b : (1 - (1 : ℝ) / 2 ^ 32) * (((128 * p2 * s0sq : Nat) : ℝ) / (2 : ℝ) ^ 32) ≤ (f : ℝ) ∧
      (f : ℝ) ≤ ((128 * p2 * s0sq : Nat) : ℝ) / (2 : ℝ) ^ 32 :=
    ⟨hdiv_lo (128 * p2 * s0sq) (le_trans (by decide) hf_lo), hdiv_hi (128 * p2 * s0sq)⟩
  have htop_lo_n : 2 ^ 32 ≤ sTop := by
    change 2 ^ 32 ≤ (detSqFp32 * f) / 2 ^ 32; rw [Nat.le_div_iff_mul_le (by decide)]
    exact le_trans (by decide : 2 ^ 32 * 2 ^ 32 ≤ 2 ^ 32 * 2 ^ 45) (Nat.mul_le_mul hd_lo hf_lo)
  have htop_b : (1 - (1 : ℝ) / 2 ^ 32) * (((detSqFp32 * f : Nat) : ℝ) / (2 : ℝ) ^ 32) ≤ (sTop : ℝ) ∧
      (sTop : ℝ) ≤ ((detSqFp32 * f : Nat) : ℝ) / (2 : ℝ) ^ 32 :=
    ⟨hdiv_lo (detSqFp32 * f) htop_lo_n, hdiv_hi (detSqFp32 * f)⟩
  have hdet_lb' : (1 - (1 : ℝ) / 2 ^ 32) * (det2m * (2 : ℝ) ^ 32) ≤ (detSqFp32 : ℝ) := by
    have hd_r : (2 : ℝ) ^ 32 ≤ (detSqFp32 : ℝ) := by exact_mod_cast hd_lo
    push_cast at hd_lb
    have h1 : (1 : ℝ) ≤ (1 / (2 : ℝ) ^ 32) * (detSqFp32 : ℝ) := by nlinarith
    nlinarith
  have hc_lo : (999 / 1000 : ℝ) ≤ (1 - (1 : ℝ) / 2 ^ 32) ^ 5 * (1 - (1 : ℝ) / 2 ^ 35) ^ 2 := by norm_num
  have hexact_pos : 0 < exact := by dsimp only [exact]; positivity
  constructor
  · have hP2_lo : (1 - (1 : ℝ) / 2 ^ 32) * (1 - (1 : ℝ) / 2 ^ 35) ^ 2 *
        (((pv : ℝ) / (2 : ℝ) ^ sp) ^ 2 * (2 : ℝ) ^ 32) ≤ (p2 : ℝ) := by
      have hsq := mul_le_mul hpFp_rel.1 hpFp_rel.1 (by positivity) (by positivity)
      have hdiv := div_le_div_of_nonneg_right hsq h232.le
      calc _ = (1 - (1 : ℝ) / 2 ^ 32) *
            (((1 - (1 : ℝ) / 2 ^ 35) * ((pv : ℝ) / (2 : ℝ) ^ sp) * (2 : ℝ) ^ 32) *
             ((1 - (1 : ℝ) / 2 ^ 35) * ((pv : ℝ) / (2 : ℝ) ^ sp) * (2 : ℝ) ^ 32) / (2 : ℝ) ^ 32) := by
            field_simp [h232.ne']
        _ ≤ (1 - (1 : ℝ) / 2 ^ 32) * ((pFp32 * pFp32 : Nat) / (2 : ℝ) ^ 32) :=
            mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_mul] using hdiv) (by norm_num)
        _ ≤ (p2 : ℝ) := hp2_b.1
    have hS0_lo : (1 - (1 : ℝ) / 2 ^ 32) * (((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * (2 : ℝ) ^ 32) ≤ (s0sq : ℝ) := by
      refine le_trans ?_ hs0sq_b.1; push_cast; field_simp [h232.ne']; exact le_rfl
    have hF_lo : (1 - (1 : ℝ) / 2 ^ 32) ^ 3 * (1 - (1 : ℝ) / 2 ^ 35) ^ 2 *
        (128 * ((pv : ℝ) / (2 : ℝ) ^ sp) ^ 2 * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * (2 : ℝ) ^ 32) ≤ (f : ℝ) := by
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hP2_lo (by norm_num : (0 : ℝ) ≤ 128)) hS0_lo (by positivity) (by positivity)
      have hdiv := div_le_div_of_nonneg_right hm h232.le
      calc _ = (1 - (1 : ℝ) / 2 ^ 32) * ((128 * ((1 - (1 : ℝ) / 2 ^ 32) * (1 - (1 : ℝ) / 2 ^ 35) ^ 2 *
              (((pv : ℝ) / (2 : ℝ) ^ sp) ^ 2 * (2 : ℝ) ^ 32)) *
              ((1 - (1 : ℝ) / 2 ^ 32) * (((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * (2 : ℝ) ^ 32))) / (2 : ℝ) ^ 32) := by
            field_simp [h232.ne']
        _ ≤ (1 - (1 : ℝ) / 2 ^ 32) * (((128 * p2 * s0sq : Nat) : ℝ) / (2 : ℝ) ^ 32) :=
            mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hdiv) (by norm_num)
        _ ≤ (f : ℝ) := hf_b.1
    have hT_lo : (1 - (1 : ℝ) / 2 ^ 32) ^ 5 * (1 - (1 : ℝ) / 2 ^ 35) ^ 2 * exact ≤ (sTop : ℝ) := by
      have hm := mul_le_mul hdet_lb' hF_lo (by positivity) (by positivity)
      have hdiv := div_le_div_of_nonneg_right hm h232.le
      calc _ = (1 - (1 : ℝ) / 2 ^ 32) *
            (((1 - (1 : ℝ) / 2 ^ 32) * (det2m * (2 : ℝ) ^ 32)) *
             ((1 - (1 : ℝ) / 2 ^ 32) ^ 3 * (1 - (1 : ℝ) / 2 ^ 35) ^ 2 *
              (128 * ((pv : ℝ) / (2 : ℝ) ^ sp) ^ 2 * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * (2 : ℝ) ^ 32)) / (2 : ℝ) ^ 32) := by
            dsimp only [exact]; field_simp [h232.ne']
        _ ≤ (1 - (1 : ℝ) / 2 ^ 32) * (((detSqFp32 * f : Nat) : ℝ) / (2 : ℝ) ^ 32) :=
            mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_mul] using hdiv) (by norm_num)
        _ ≤ (sTop : ℝ) := htop_b.1
    exact (mul_le_mul_of_nonneg_right hc_lo hexact_pos.le).trans hT_lo
  · have hP2_hi : (p2 : ℝ) ≤ ((pv : ℝ) / (2 : ℝ) ^ sp) ^ 2 * (2 : ℝ) ^ 32 := by
      refine hp2_b.2.trans ?_; push_cast
      have hsq := mul_le_mul hpFp_rel.2 hpFp_rel.2 (by positivity) (by positivity)
      calc (pFp32 : ℝ) * (pFp32 : ℝ) / (2 : ℝ) ^ 32
          ≤ (((pv : ℝ) / (2 : ℝ) ^ sp) * (2 : ℝ) ^ 32) * (((pv : ℝ) / (2 : ℝ) ^ sp) * (2 : ℝ) ^ 32) / (2 : ℝ) ^ 32 :=
            div_le_div_of_nonneg_right hsq h232.le
        _ = ((pv : ℝ) / (2 : ℝ) ^ sp) ^ 2 * (2 : ℝ) ^ 32 := by field_simp [h232.ne']
    have hS0_hi : (s0sq : ℝ) ≤ ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * (2 : ℝ) ^ 32 := by
      refine hs0sq_b.2.trans_eq ?_; push_cast; field_simp [h232.ne']
    have hF_hi : (f : ℝ) ≤ 128 * ((pv : ℝ) / (2 : ℝ) ^ sp) ^ 2 * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * (2 : ℝ) ^ 32 := by
      refine hf_b.2.trans ?_; push_cast
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hP2_hi (by norm_num : (0 : ℝ) ≤ 128)) hS0_hi (by positivity) (by positivity)
      exact (div_le_div_of_nonneg_right hm h232.le).trans_eq (by field_simp [h232.ne'])
    have hT_hi : (sTop : ℝ) ≤ (10001 / 10000 : ℝ) * exact := by
      refine htop_b.2.trans ?_; push_cast
      have hm := mul_le_mul hd_ub hF_hi (by positivity) (by positivity)
      exact (div_le_div_of_nonneg_right hm h232.le).trans_eq (by dsimp only [exact]; field_simp [h232.ne'])
    exact hT_hi.trans (mul_le_mul_of_nonneg_right (by norm_num) hexact_pos.le)

-- =====================================================================
-- Section 7: `step1_hN_post_bound` (`2^76 ≤ N_j < 2^104`) & `Babai` Slot Words
-- =====================================================================

theorem getU_eq_getS_toNat_of_pos {s : State} {ptr L : Nat} (h : 0 < getS s ptr L) :
    (getS s ptr L).toNat = getU s ptr L := by
  unfold getS at h ⊢; dsimp only at h ⊢
  by_cases hpos : getU s ptr L < 2 ^ (64 * L - 1)
  · rw [ite_eq_left hpos]; exact Int.toNat_natCast _
  · rw [ite_eq_right hpos] at h
    have hlt := getU_lt s ptr L
    omega

private theorem two_pow_104_mul_const_lo :
    (2 : ℝ) ^ 76 * (1001 / 1000 : ℝ) ≤
      (1 - (2 : ℝ) ^ (-192 : ℤ)) * (314 / 100 : ℝ) * (2 : ℝ) ^ 104 * ((1 : ℝ) / 1240) ^ 2 / (128 * 2 ^ 2) := by
  have h104 : (2 : ℝ) ^ 104 = (2 : ℝ) ^ 76 * (2 : ℝ) ^ 28 := by rw [← pow_add]
  rw [h104]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ 76 := by positivity
  have hnum : (1001 / 1000 : ℝ) ≤
      (1 - (2 : ℝ) ^ (-192 : ℤ)) * (314 / 100 : ℝ) * (2 : ℝ) ^ 28 * ((1 : ℝ) / 1240) ^ 2 / (128 * 2 ^ 2) := by
    have h192 : (2 : ℝ) ^ (-192 : ℤ) ≤ 1 / 1000 := by
      rw [zpow_neg, show (192 : ℤ) = (192 : Nat) from rfl, zpow_natCast, ← one_div,
        one_div_le_one_div (by positivity) (by norm_num)]
      have : (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
      exact this.trans (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 192))
    have hc : (1001 / 1000 : ℝ) ≤ (999 / 1000 : ℝ) * (314 / 100 : ℝ) * (2 : ℝ) ^ 28 * ((1 : ℝ) / 1240) ^ 2 / (128 * 2 ^ 2) := by
      norm_num
    nlinarith
  have := mul_le_mul_of_nonneg_left hnum hpos.le
  linarith

private theorem two_pow_104_mul_const_hi :
    (1 + (2 : ℝ) ^ (-192 : ℤ)) * (315 / 100 : ℝ) * (2 : ℝ) ^ 104 * (60089 / 10000 : ℝ) ^ 2 / (128 * 1 ^ 2) <
      (2 : ℝ) ^ 104 * (999 / 1000 : ℝ) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ 104 := by positivity
  have h192 : (2 : ℝ) ^ (-192 : ℤ) ≤ 1 / 1000 := by
    rw [zpow_neg, show (192 : ℤ) = (192 : Nat) from rfl, zpow_natCast, ← one_div,
      one_div_le_one_div (by positivity) (by norm_num)]
    have : (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
    exact this.trans (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 192))
  have hc : (1001 / 1000 : ℝ) * (315 / 100 : ℝ) * (60089 / 10000 : ℝ) ^ 2 / 128 < 999 / 1000 := by norm_num
  have h1 : (1 + (2 : ℝ) ^ (-192 : ℤ)) * (315 / 100 : ℝ) * (60089 / 10000 : ℝ) ^ 2 / 128 < 999 / 1000 := by nlinarith
  have := mul_lt_mul_of_pos_left h1 hpos
  linarith

/-- Exact `2^76 ≤ N_j < 2^104` proof for `Step1Trial.hN_post` (ALL `40 ≤ m ≤ k ≤ 65`,
ALL `2^32 ≤ s0Fp32 < 2^33`, ALL `p ∈ [257, 2^143]`). -/
theorem step1_hN_post_bound {k m sp pv s0Fp32 detSqFp32 : Nat} {det2m : ℝ}
    {B_LLL : Fin k → Fin k → Int} {D_j : Nat → Nat}
    (hm40 : 40 ≤ m) (hmk : m ≤ k) (_hk65 : k ≤ 65)
    (hp_lo : 2 ^ (sp + 3) ≤ pv) (hp_hi : pv < 2 ^ (sp + 4)) (hp_lt143 : pv < 2 ^ 143) (_hsp : sp ≤ 139)
    (hs_lo : 2 ^ 32 ≤ s0Fp32) (hs_hi : s0Fp32 < 2 ^ 33)
    (hd_lo : 2 ^ 32 ≤ detSqFp32) (hdet_pos : 0 < det2m)
    (hd_lb : det2m * (2 : ℝ) ^ 32 < ((detSqFp32 + 1 : Nat) : ℝ))
    (hd_ub : (detSqFp32 : ℝ) ≤ (10001 / 10000 : ℝ) * det2m * (2 : ℝ) ^ 32)
    (hB_det : (Matrix.of B_LLL).det ≠ 0)
    (hprod : ∏ i ∈ Finset.range m, gsSqR B_LLL i = (pv : ℝ) ^ (2 * (m - 1)) * det2m ^ m)
    (hub : ∀ j < m, gsSqR B_LLL j ≤ (pv : ℝ) ^ 2 * (((dimEntry m).bNum : ℝ) / 10000) ^ 2 * det2m)
    (hlov : ∀ a, a + 1 < m →
      gsSqR B_LLL a ≤ (136 / 100 : ℝ) * gsSqR B_LLL (a + 1))
    (hD_err : ∀ j < m,
      |(D_j j : ℝ) / (2 : ℝ) ^ 384 - gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp)| ≤
        ((8 : ℝ) ^ j / (2 : ℝ) ^ 384) * (gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp)))
    (hpass : ((pv * pv * (detSqFp32 + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38) < D_j 0) :
    let sTop := computeSTopSqModel ((pv * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
    ∀ j < m,
      let N := ((D_j j * PI_136) / 2 ^ 384) / sTop
      2 ^ 76 ≤ N ∧ N < 2 ^ 104 := by
  intro sTop
  have hm1 : 1 ≤ m := by omega
  have hm65 : m ≤ 65 := by omega
  have hp_pos : (0 : ℝ) < (pv : ℝ) := by exact_mod_cast (lt_of_lt_of_le (Nat.pow_pos (by decide)) hp_lo)
  have h2sp : (0 : ℝ) < (2 : ℝ) ^ (2 * sp) := by positivity
  have h2384 : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hscale_pos : 0 < (pv : ℝ) ^ 2 * det2m := by positivity
  let ρ : Fin m → ℝ := fun j => Real.sqrt (gsSqR B_LLL j.val / ((pv : ℝ) ^ 2 * det2m))
  have hρ_sq : ∀ j : Fin m, (ρ j) ^ 2 = gsSqR B_LLL j.val / ((pv : ℝ) ^ 2 * det2m) := fun j =>
    Real.sq_sqrt (div_nonneg (gsSqR_pos hB_det j.val).le hscale_pos.le)
  have hρ_pos : ∀ j : Fin m, 0 < ρ j := fun j =>
    Real.sqrt_pos.mpr (div_pos (gsSqR_pos hB_det j.val) hscale_pos)
  have hp_posN : 0 < pv := lt_of_lt_of_le (Nat.pow_pos (by decide)) hp_lo
  have hρ_det : ∏ j : Fin m, ρ j = 1 / (pv : ℝ) := by
    have hsq_eq : (∏ j : Fin m, ρ j) ^ 2 = (1 / (pv : ℝ)) ^ 2 := by
      rw [← Finset.prod_pow]
      have h1 : ∏ j : Fin m, (ρ j) ^ 2 =
          (∏ j ∈ Finset.range m, gsSqR B_LLL j) / ((pv : ℝ) ^ 2 * det2m) ^ m := by
        rw [← Fin.prod_univ_eq_prod_range, show ((pv : ℝ) ^ 2 * det2m) ^ m = ∏ _j : Fin m, ((pv : ℝ) ^ 2 * det2m) by
          rw [Finset.prod_const, Finset.card_fin], ← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun j _ => hρ_sq j
      rw [h1, hprod, mul_pow, ← pow_mul, show 2 * m = 2 * (m - 1) + 2 by omega, pow_add]
      field_simp [hp_pos.ne', hdet_pos.ne']
    have hprod_nn : 0 ≤ ∏ j : Fin m, ρ j := Finset.prod_nonneg fun j _ => (hρ_pos j).le
    have hdiff : ((∏ j : Fin m, ρ j) - 1 / (pv : ℝ)) * ((∏ j : Fin m, ρ j) + 1 / (pv : ℝ)) = 0 := by
      have : ((∏ j : Fin m, ρ j) - 1 / (pv : ℝ)) * ((∏ j : Fin m, ρ j) + 1 / (pv : ℝ)) =
          (∏ j : Fin m, ρ j) ^ 2 - (1 / (pv : ℝ)) ^ 2 := by ring
      linarith only [hsq_eq, this]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by positivity))
  have hρ_ub : ∀ j : Fin m, ρ j ≤ ((dimEntry m).bNum : ℝ) / 10000 := fun j =>
    Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ hscale_pos).mpr (by linarith [hub j.val j.isLt])⟩
  have hρ_siegel : ∀ i j : Fin m, i ≤ j →
      (100 / 136 : ℝ) ^ (j.val - i.val) * (ρ i) ^ 2 ≤ (ρ j) ^ 2 := by
    intro i j hij
    have hstep : ∀ d, i.val + d < m →
        (100 / 136 : ℝ) ^ d * gsSqR B_LLL i.val ≤ gsSqR B_LLL (i.val + d) := by
      intro d; induction d with
      | zero => intro _; simp only [pow_zero, one_mul, Nat.add_zero, le_refl]
      | succ d ih =>
        intro hd
        have h1 := ih (by omega); have h2 := hlov (i.val + d) (by omega)
        rw [show i.val + (d + 1) = i.val + d + 1 by omega, pow_succ]
        calc (100 / 136 : ℝ) ^ d * (100 / 136 : ℝ) * gsSqR B_LLL i.val
            = (100 / 136 : ℝ) * ((100 / 136 : ℝ) ^ d * gsSqR B_LLL i.val) := by ring
          _ ≤ (100 / 136 : ℝ) * gsSqR B_LLL (i.val + d) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ ≤ gsSqR B_LLL (i.val + d + 1) := by linarith
    have hraw := hstep (j.val - i.val) (by have : i.val ≤ j.val := hij; omega)
    rw [Nat.add_sub_of_le (show i.val ≤ j.val from hij)] at hraw
    rw [hρ_sq i, hρ_sq j, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hraw hscale_pos.le
  have herr_sm : ∀ j < m, (8 : ℝ) ^ j / (2 : ℝ) ^ 384 ≤ (2 : ℝ) ^ (-192 : ℤ) := fun j hj => by
    have h8 : (8 : ℝ) ^ j ≤ (2 : ℝ) ^ 192 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ 192 / (2 : ℝ) ^ 384 = (2 : ℝ) ^ (-192 : ℤ) := by
      rw [← zpow_natCast (2 : ℝ) 192, ← zpow_natCast (2 : ℝ) 384, ← zpow_sub₀ (by norm_num)]
      congr 1
    exact (div_le_div_of_nonneg_right h8 h2384.le).trans_eq h2
  have h192_sm : (2 : ℝ) ^ (-192 : ℤ) ≤ 1 / 1000 := by
    rw [zpow_neg, show (192 : ℤ) = (192 : Nat) from rfl, zpow_natCast, ← one_div,
      one_div_le_one_div (by positivity) (by norm_num)]
    have : (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
    exact this.trans (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 192))
  have hρ_0 : (1 : ℝ) / 9 ≤ ρ ⟨0, by omega⟩ := by
    have hX_lt : (pv * pv * (detSqFp32 + 1)) * 2 ^ 384 < D_j 0 * 2 ^ (2 * sp + 38) := by
      have hdm := Nat.div_add_mod ((pv * pv * (detSqFp32 + 1)) * 2 ^ 384) (2 ^ (2 * sp + 38))
      have hrm := Nat.mod_lt ((pv * pv * (detSqFp32 + 1)) * 2 ^ 384) (Nat.pow_pos (n := 2 * sp + 38) (by decide : 0 < 2))
      have h2 := Nat.mul_le_mul_right (2 ^ (2 * sp + 38)) (show _ / _ + 1 ≤ D_j 0 from hpass)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (2 ^ (2 * sp + 38))] at h2; omega
    have hXR : (pv : ℝ) ^ 2 * ((detSqFp32 + 1 : Nat) : ℝ) * (2 : ℝ) ^ 384 <
        (D_j 0 : ℝ) * (2 : ℝ) ^ (2 * sp + 38) := by
      have : ((pv * pv * (detSqFp32 + 1) * 2 ^ 384 : Nat) : ℝ) < ((D_j 0 * 2 ^ (2 * sp + 38) : Nat) : ℝ) := by
        exact_mod_cast hX_lt
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sq] using this
    have hd0_hi : (D_j 0 : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + (2 : ℝ) ^ (-192 : ℤ)) * (gsSqR B_LLL 0 / (2 : ℝ) ^ (2 * sp)) := by
      have h1 := (abs_le.mp (hD_err 0 (by omega))).2; have h2 := herr_sm 0 (by omega)
      have hnn : 0 ≤ gsSqR B_LLL 0 / (2 : ℝ) ^ (2 * sp) := div_nonneg (gsSqR_pos hB_det 0).le h2sp.le
      have h3 := mul_le_mul_of_nonneg_right h2 hnn
      linarith
    have hdet_mul : (pv : ℝ) ^ 2 * det2m * (2 : ℝ) ^ 32 < (pv : ℝ) ^ 2 * ((detSqFp32 + 1 : Nat) : ℝ) := by
      calc _ = (pv : ℝ) ^ 2 * (det2m * (2 : ℝ) ^ 32) := by ring
        _ < _ := mul_lt_mul_of_pos_left hd_lb (by positivity)
    have h1 : (pv : ℝ) ^ 2 * det2m * (2 : ℝ) ^ 32 <
        ((D_j 0 : ℝ) / (2 : ℝ) ^ 384) * (2 : ℝ) ^ (2 * sp + 38) := by
      have hd := div_lt_div_of_pos_right hXR h2384
      have hsimp : (pv : ℝ) ^ 2 * ((detSqFp32 + 1 : Nat) : ℝ) * (2 : ℝ) ^ 384 / (2 : ℝ) ^ 384 =
          (pv : ℝ) ^ 2 * ((detSqFp32 + 1 : Nat) : ℝ) := by field_simp [h2384.ne']
      rw [hsimp, mul_div_right_comm] at hd
      exact hdet_mul.trans hd
    have hpow : (2 : ℝ) ^ (2 * sp + 38) = (2 : ℝ) ^ (2 * sp) * (64 * (2 : ℝ) ^ 32) := by
      rw [pow_add, show (2 : ℝ) ^ 38 = 64 * (2 : ℝ) ^ 32 by rw [show (38 : Nat) = 6 + 32 by decide, pow_add]; norm_num]
    have h2 := mul_le_mul_of_nonneg_right hd0_hi (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * sp + 38))
    rw [hpow] at h1 h2
    have h3 : (1 + (2 : ℝ) ^ (-192 : ℤ)) * (gsSqR B_LLL 0 / (2 : ℝ) ^ (2 * sp)) * ((2 : ℝ) ^ (2 * sp) * (64 * (2 : ℝ) ^ 32)) =
        (1 + (2 : ℝ) ^ (-192 : ℤ)) * gsSqR B_LLL 0 * (64 * (2 : ℝ) ^ 32) := by field_simp [h2sp.ne']
    rw [h3] at h2
    have h4 : (pv : ℝ) ^ 2 * det2m < 64 * (1 + (2 : ℝ) ^ (-192 : ℤ)) * gsSqR B_LLL 0 := by
      have h5 := lt_of_lt_of_le h1 h2
      have h32 : (0 : ℝ) < (2 : ℝ) ^ 32 := by positivity
      exact lt_of_mul_lt_mul_right (by linarith only [h5] : (pv : ℝ) ^ 2 * det2m * (2 : ℝ) ^ 32 <
        (64 * (1 + (2 : ℝ) ^ (-192 : ℤ)) * gsSqR B_LLL 0) * (2 : ℝ) ^ 32) h32.le
    have hsq0 : ((1 : ℝ) / 9) ^ 2 ≤ (ρ ⟨0, by omega⟩) ^ 2 := by
      rw [hρ_sq, le_div_iff₀ hscale_pos]
      have h64 : (64 : ℝ) * (2 : ℝ) ^ (-192 : ℤ) ≤ 17 :=
        (mul_le_mul_of_nonneg_left h192_sm (by norm_num : (0 : ℝ) ≤ 64)).trans (by norm_num)
      have hc : (64 : ℝ) * (1 + (2 : ℝ) ^ (-192 : ℤ)) ≤ 81 := by linarith only [h64]
      have hmul := mul_le_mul_of_nonneg_right hc (gsSqR_pos hB_det 0).le
      have h81 : (pv : ℝ) ^ 2 * det2m ≤ 81 * gsSqR B_LLL 0 := le_of_lt (h4.trans_le hmul)
      nlinarith only [h81]
    have hdiff : 0 ≤ (ρ ⟨0, by omega⟩ - (1 : ℝ) / 9) * (ρ ⟨0, by omega⟩ + (1 : ℝ) / 9) := by
      have heq : (ρ ⟨0, by omega⟩ - (1 : ℝ) / 9) * (ρ ⟨0, by omega⟩ + (1 : ℝ) / 9) =
          (ρ ⟨0, by omega⟩) ^ 2 - ((1 : ℝ) / 9) ^ 2 := by ring
      linarith only [hsq0, heq]
    have hsum_pos : 0 < ρ ⟨0, by omega⟩ + (1 : ℝ) / 9 := by linarith only [hρ_pos ⟨0, by omega⟩]
    exact le_of_sub_nonneg (nonneg_of_mul_nonneg_left hdiff hsum_pos)
  have hρ_lb : ∀ j : Fin m, (1 : ℝ) / 1240 ≤ ρ j :=
    min_rk_dim_super_r9 hm40 hm65 hp_posN hp_lt143 ρ hρ_pos hρ_det hρ_ub hρ_0 hρ_siegel
  have hsTop_b := computeSTopSqModel_rel_bounds hp_lo hp_hi hs_lo hs_hi hd_lo hdet_pos hd_lb hd_ub
  have hpi_b := pi_136_approx
  have hpi_lo : (314 / 100 : ℝ) ≤ (PI_136 : ℝ) / (2 : ℝ) ^ 136 := by
    have h1 := Real.pi_gt_d4; have h2 := (abs_lt.mp hpi_b).1
    have h3 : (2 : ℝ) ^ (-66 : ℤ) ≤ 1 / 10000 := by
      rw [zpow_neg, show (66 : ℤ) = (66 : Nat) from rfl, zpow_natCast, ← one_div,
        one_div_le_one_div (by positivity) (by norm_num)]
      have : (10000 : ℝ) ≤ (2 : ℝ) ^ 14 := by norm_num
      exact this.trans (pow_le_pow_right₀ (by norm_num) (by decide : 14 ≤ 66))
    linarith
  have hpi_hi : (PI_136 : ℝ) / (2 : ℝ) ^ 136 ≤ (315 / 100 : ℝ) := by
    have h1 := Real.pi_lt_d4; have h2 := (abs_lt.mp hpi_b).2
    have h3 : (2 : ℝ) ^ (-66 : ℤ) ≤ 1 / 10000 := by
      rw [zpow_neg, show (66 : ℤ) = (66 : Nat) from rfl, zpow_natCast, ← one_div,
        one_div_le_one_div (by positivity) (by norm_num)]
      have : (10000 : ℝ) ≤ (2 : ℝ) ^ 14 := by norm_num
      exact this.trans (pow_le_pow_right₀ (by norm_num) (by decide : 14 ≤ 66))
    linarith
  have hb_le60089 : ((dimEntry m).bNum : ℝ) ≤ 60089 := by
    have hb := List.all_eq_true.mp
      (by decide : (List.range 26).all (fun i => decide ((dimEntry (40 + i)).bNum ≤ 60089)) = true)
      (m - 40) (List.mem_range.mpr (by omega))
    rw [show 40 + (m - 40) = m by omega] at hb
    exact_mod_cast of_decide_eq_true hb
  intro j hj
  have hρ_sq_lo : ((1 : ℝ) / 1240) ^ 2 ≤ (ρ ⟨j, hj⟩) ^ 2 := pow_le_pow_left₀ (by norm_num) (hρ_lb ⟨j, hj⟩) 2
  have hρ_sq_hi : (ρ ⟨j, hj⟩) ^ 2 ≤ (60089 / 10000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (hρ_pos ⟨j, hj⟩).le ((hρ_ub ⟨j, hj⟩).trans (div_le_div_of_nonneg_right hb_le60089 (by norm_num))) 2
  have hDj_lo : (1 - (2 : ℝ) ^ (-192 : ℤ)) * (gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp)) ≤ (D_j j : ℝ) / (2 : ℝ) ^ 384 := by
    have := (abs_le.mp (hD_err j hj)).1; have := herr_sm j hj
    have hnn : 0 ≤ gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp) := div_nonneg (gsSqR_pos hB_det j).le h2sp.le; nlinarith
  have hDj_hi : (D_j j : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + (2 : ℝ) ^ (-192 : ℤ)) * (gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp)) := by
    have := (abs_le.mp (hD_err j hj)).2; have := herr_sm j hj
    have hnn : 0 ≤ gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp) := div_nonneg (gsSqR_pos hB_det j).le h2sp.le; nlinarith
  set exact := 128 * ((pv : ℝ) / (2 : ℝ) ^ sp) ^ 2 * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * det2m * (2 : ℝ) ^ 32
  have hs0_loR : (1 : ℝ) ≤ (s0Fp32 : ℝ) / (2 : ℝ) ^ 32 := by rw [one_le_div (by positivity)]; exact_mod_cast hs_lo
  have hs0_hiR : (s0Fp32 : ℝ) / (2 : ℝ) ^ 32 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show s0Fp32 ≤ 2 * 2 ^ 32 by rw [show 2 * 2 ^ 32 = 2 ^ 33 by decide]; exact hs_hi.le)
  have hgs_eq : gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp) = ((pv : ℝ) / (2 : ℝ) ^ sp) ^ 2 * det2m * (ρ ⟨j, hj⟩) ^ 2 := by
    rw [hρ_sq]; dsimp only
    rw [show (2 : ℝ) ^ (2 * sp) = ((2 : ℝ) ^ sp) ^ 2 by rw [← pow_mul, mul_comm], div_pow]
    field_simp [hscale_pos.ne', (by positivity : (2 : ℝ) ^ sp ≠ 0)]
  have hexact_pos : 0 < exact := by dsimp only [exact]; positivity
  have hsTop_pos : 0 < sTop := by exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (999 / 1000 : ℝ) * exact) hsTop_b.1
  have hratio_eq : ((D_j j : ℝ) / (2 : ℝ) ^ 384) * ((PI_136 : ℝ) / (2 : ℝ) ^ 136) * (2 : ℝ) ^ 136 / exact =
      (((D_j j : ℝ) / (2 : ℝ) ^ 384) / (gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp))) *
      ((PI_136 : ℝ) / (2 : ℝ) ^ 136) * (2 : ℝ) ^ 104 * (ρ ⟨j, hj⟩) ^ 2 /
      (128 * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2) := by
    rw [hgs_eq]; dsimp only [exact]
    rw [show (2 : ℝ) ^ 136 = (2 : ℝ) ^ 104 * (2 : ℝ) ^ 32 by rw [← pow_add]]
    field_simp [(by positivity : ((pv : ℝ) / (2 : ℝ) ^ sp) ^ 2 ≠ 0), hdet_pos.ne',
      (by positivity : ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 ≠ 0), (by positivity : (2 : ℝ) ^ 32 ≠ 0),
      (hρ_pos ⟨j, hj⟩).ne']
  have hD_gs_pos : 0 < gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp) := div_pos (gsSqR_pos hB_det j) h2sp
  constructor
  · rw [Nat.le_div_iff_mul_le hsTop_pos, Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
    suffices hR : ((2 ^ 76 * sTop * 2 ^ 384 : Nat) : ℝ) ≤ ((D_j j * PI_136 : Nat) : ℝ) by exact_mod_cast hR
    have hlo1 : (2 : ℝ) ^ 76 * ((1001 / 1000 : ℝ) * exact) ≤
        ((D_j j : ℝ) / (2 : ℝ) ^ 384) * ((PI_136 : ℝ) / (2 : ℝ) ^ 136) * (2 : ℝ) ^ 136 := by
      rw [← mul_assoc, ← le_div_iff₀ hexact_pos]
      refine two_pow_104_mul_const_lo.trans ?_; rw [hratio_eq]
      exact div_le_div₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul ((le_div_iff₀ hD_gs_pos).mpr hDj_lo) hpi_lo (by norm_num) (by positivity))
          (by positivity)) hρ_sq_lo (by positivity) (by positivity))
        (by positivity) (by nlinarith [hs0_hiR])
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]
    calc (2 : ℝ) ^ 76 * (sTop : ℝ) * (2 : ℝ) ^ 384
        ≤ (((D_j j : ℝ) / (2 : ℝ) ^ 384) * ((PI_136 : ℝ) / (2 : ℝ) ^ 136) * (2 : ℝ) ^ 136) * (2 : ℝ) ^ 384 :=
          mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hsTop_b.2 (by positivity)).trans hlo1) h2384.le
      _ = (D_j j : ℝ) * (PI_136 : ℝ) := by field_simp [h2384.ne', (by positivity : (2 : ℝ) ^ 136 ≠ 0)]
  · rw [Nat.div_lt_iff_lt_mul hsTop_pos]
    have hdiv_le : ((D_j j * PI_136) / 2 ^ 384 : Nat) ≤ ((D_j j : ℝ) * (PI_136 : ℝ)) / (2 : ℝ) ^ 384 := by
      rw [le_div_iff₀ h2384]; exact_mod_cast Nat.div_mul_le_self (D_j j * PI_136) (2 ^ 384)
    suffices hR : ((D_j j : ℝ) * (PI_136 : ℝ)) / (2 : ℝ) ^ 384 < (2 : ℝ) ^ 104 * (sTop : ℝ) by
      exact_mod_cast lt_of_le_of_lt hdiv_le hR
    have hhi1 : ((D_j j : ℝ) / (2 : ℝ) ^ 384) * ((PI_136 : ℝ) / (2 : ℝ) ^ 136) * (2 : ℝ) ^ 136 <
        (2 : ℝ) ^ 104 * ((999 / 1000 : ℝ) * exact) := by
      rw [← mul_assoc, ← div_lt_iff₀ hexact_pos, hratio_eq]
      refine lt_of_le_of_lt ?_ two_pow_104_mul_const_hi
      exact div_le_div₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul ((div_le_iff₀ hD_gs_pos).mpr hDj_hi) hpi_hi (by positivity) (by positivity))
          (by positivity)) hρ_sq_hi (by positivity) (by positivity))
        (by positivity) (by nlinarith [hs0_loR])
    calc (D_j j : ℝ) * (PI_136 : ℝ) / (2 : ℝ) ^ 384
        = ((D_j j : ℝ) / (2 : ℝ) ^ 384) * ((PI_136 : ℝ) / (2 : ℝ) ^ 136) * (2 : ℝ) ^ 136 := by
          field_simp [h2384.ne', (by positivity : (2 : ℝ) ^ 136 ≠ 0)]
      _ < (2 : ℝ) ^ 104 * ((999 / 1000 : ℝ) * exact) := hhi1
      _ ≤ (2 : ℝ) ^ 104 * (sTop : ℝ) := mul_le_mul_of_nonneg_left hsTop_b.1 (by positivity)

/-- **Uniform `Babai` Slot-Word Certificate (`8` Light / `10` Heavy, Real Superlattice):**
For ALL `40 ≤ m ≤ k ≤ 65`, ALL `2^32 ≤ s0Fp32 < (if m ≤ 52 then 27 else 23) * 2^28`,
`pv < 2^24` (Light) / `pv < 2^143` (Heavy), ALL `l ∈ [1, L_f]`,
`wordsPerVec (initParams M_b D_b csSq).B ≤ towerSlotWords isHeavy`. -/
theorem step1_babai_slot_words_ok {k m sp pv s0Fp32 detSqFp32 dShift l : Nat} {isHeavy : Bool}
    {det2m : ℝ} {B_LLL : Fin k → Fin k → Int} {D_j : Nat → Nat}
    {M_b : Fin m → Fin m → Int}
    (hm40 : 40 ≤ m) (hmk : m ≤ k) (_hk65 : k ≤ 65)
    (hp_lo : 2 ^ (sp + 3) ≤ pv) (hp_hi : pv < 2 ^ (sp + 4))
    (hp_mode : pv < if isHeavy then 2 ^ 143 else 2 ^ 24)
    (hs_lo : 2 ^ 32 ≤ s0Fp32) (hs_hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hd_lo : 2 ^ 32 ≤ detSqFp32) (hdet_pos : 0 < det2m)
    (hd_lb : det2m * (2 : ℝ) ^ 32 < ((detSqFp32 + 1 : Nat) : ℝ))
    (hd_ub : (detSqFp32 : ℝ) ≤ (10001 / 10000 : ℝ) * det2m * (2 : ℝ) ^ 32)
    (hB_det : (Matrix.of B_LLL).det ≠ 0)
    (hprod : ∏ i ∈ Finset.range m, gsSqR B_LLL i = (pv : ℝ) ^ (2 * (m - 1)) * det2m ^ m)
    (hD_err : ∀ j < m,
      |(D_j j : ℝ) / (2 : ℝ) ^ 384 - gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp)| ≤
        ((8 : ℝ) ^ j / (2 : ℝ) ^ 384) * (gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp)))
    (hD_bmax : ∀ j < m, gsSqR B_LLL j ≤ (pv : ℝ) ^ 2 * (60089 / 10000 : ℝ) ^ 2 * det2m)
    (hl1 : 1 ≤ l) (hlL : l ≤ towerLevels isHeavy)
    (hDb_ge : ∀ j : Fin m, 512 ≤ D_j j.val / 2 ^ dShift)
    (hCap : (2 * (computeSTopSqModel ((pv * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32 * 2 ^ 352)) / 2 ^ dShift < 2 ^ 41) :
    let sTop := computeSTopSqModel ((pv * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
    let d := towerLevelDesc m isHeavy l
    let csSq := levelCsSqModel sTop dShift (towerLevels isHeavy) (towerTopShift isHeavy) l d.shift
    wordsPerVec (initParams M_b (fun j : Fin m => D_j j.val / 2 ^ dShift) csSq).B ≤
      towerSlotWords isHeavy := by
  intro sTop d csSq
  have hm65 : m ≤ 65 := by omega
  set Lf := towerLevels isHeavy
  set topShift := towerTopShift isHeavy
  set c : ℝ := 19 / 20
  have hsh_eq : d.shift = (if isHeavy then heavyLevelShift l else lightLevelShift l) := by
    cases isHeavy <;> rfl
  have hexp_b : 2 * (topShift - d.shift) ≤ (Lf - l) + 1 := by
    rw [hsh_eq]
    cases isHeavy
    · change l ≤ 11 at hlL
      change 2 * (2 - lightLevelShift l) ≤ (11 - l) + 1
      interval_cases l <;> decide
    · change l ≤ 13 at hlL
      change 2 * (3 - heavyLevelShift l) ≤ (13 - l) + 1
      interval_cases l <;> decide
  have hcs_b := levelCsSqModel_bounds (sTopSq := sTop) (dShift := dShift) (Lf := Lf)
    (topShift := topShift) (l := l) (shift_l := d.shift) hCap hexp_b
  have hs_hi33 : s0Fp32 < 2 ^ 33 := by split_ifs at hs_hi <;> omega
  have hsTop_b := computeSTopSqModel_rel_bounds hp_lo hp_hi hs_lo hs_hi33 hd_lo hdet_pos hd_lb hd_ub
  set exact := 128 * ((pv : ℝ) / (2 : ℝ) ^ sp) ^ 2 * ((s0Fp32 : ℝ) / (2 : ℝ) ^ 32) ^ 2 * det2m * (2 : ℝ) ^ 32
  have hp_pos : (0 : ℝ) < (pv : ℝ) := by exact_mod_cast (lt_of_lt_of_le (Nat.pow_pos (by decide)) hp_lo)
  have h2sp : (0 : ℝ) < (2 : ℝ) ^ (2 * sp) := by positivity
  have h2384 : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have h2dsh : (0 : ℝ) < (2 : ℝ) ^ dShift := by positivity
  have h192_sm : (2 : ℝ) ^ (-192 : ℤ) ≤ 1 / 1000 := by
    rw [zpow_neg, show (192 : ℤ) = (192 : Nat) from rfl, zpow_natCast, ← one_div,
      one_div_le_one_div (by positivity) (by norm_num)]
    have : (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
    exact this.trans (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 192))
  let D_b : Fin m → Nat := fun j => D_j j.val / 2 ^ dShift
  let r : Fin m → ℝ := fun j => Real.sqrt (D_b j : ℝ)
  let s_l : ℝ := Real.sqrt (csSq : ℝ) / c
  have hDb_pos : ∀ j : Fin m, 0 < D_b j := fun j => lt_of_lt_of_le (by decide : 0 < 512) (hDb_ge j)
  have hr_pos : ∀ j : Fin m, 0 < r j := fun j => Real.sqrt_pos.mpr (by exact_mod_cast hDb_pos j)
  have hs_pos : 0 < s_l := div_pos (Real.sqrt_pos.mpr (by exact_mod_cast hcs_b.1)) (by norm_num)
  have hratio : ∀ j : Fin m, (D_b j : ℝ) / (csSq : ℝ) = (r j) ^ 2 / (c * s_l) ^ 2 := fun j => by
    have hcs_r : c * s_l = Real.sqrt (csSq : ℝ) := by dsimp only [s_l]; field_simp [(by norm_num : c ≠ 0)]
    rw [hcs_r, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  have hinit := (initParams_nonoverflow_and_bound M_b D_b csSq r (fun _ _ => 0)
    hDb_pos hcs_b.1 (lt_trans hcs_b.2 (by decide)) hr_pos hs_pos (by norm_num) hratio).2.2.1
  set D_scale : ℝ := (pv : ℝ) ^ 2 * det2m * (2 : ℝ) ^ 384 / ((2 : ℝ) ^ (2 * sp) * (2 : ℝ) ^ dShift)
  have hDs_pos : 0 < D_scale := by dsimp only [D_scale]; positivity
  have hDb_lo : ∀ j : Fin m,
      (510 / 512 : ℝ) * (gsSqR B_LLL j.val / ((pv : ℝ) ^ 2 * det2m)) ≤ (r j) ^ 2 / D_scale := fun j => by
    have hdb512 : (512 : ℝ) ≤ (D_b j : ℝ) := by exact_mod_cast hDb_ge j
    have hdb_div : (511 / 512 : ℝ) * ((D_j j.val : ℝ) / (2 : ℝ) ^ dShift) ≤ (D_b j : ℝ) := by
      have hdm := Nat.div_add_mod (D_j j.val) (2 ^ dShift)
      have hrm := Nat.mod_lt (D_j j.val) (Nat.pow_pos (n := dShift) (by decide : 0 < 2))
      have hlt : (D_j j.val : ℝ) / (2 : ℝ) ^ dShift < (D_b j : ℝ) + 1 := by
        rw [div_lt_iff₀ h2dsh]; dsimp only [D_b]
        exact_mod_cast (show D_j j.val < (D_j j.val / 2 ^ dShift + 1) * 2 ^ dShift by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (2 ^ dShift)]; omega)
      linarith
    have herr_sm : (8 : ℝ) ^ j.val / (2 : ℝ) ^ 384 ≤ (2 : ℝ) ^ (-192 : ℤ) := by
      have h8 : (8 : ℝ) ^ j.val ≤ (2 : ℝ) ^ 192 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact (div_le_div_of_nonneg_right h8 h2384.le).trans_eq (by
        rw [← zpow_natCast (2 : ℝ) 192, ← zpow_natCast (2 : ℝ) 384, ← zpow_sub₀ (by norm_num)]; congr 1)
    have hDj_lo : (1 - (2 : ℝ) ^ (-192 : ℤ)) * (gsSqR B_LLL j.val / (2 : ℝ) ^ (2 * sp)) ≤
        (D_j j.val : ℝ) / (2 : ℝ) ^ 384 := by
      have := (abs_le.mp (hD_err j.val j.isLt)).1
      have hnn : 0 ≤ gsSqR B_LLL j.val / (2 : ℝ) ^ (2 * sp) := div_nonneg (gsSqR_pos hB_det j.val).le h2sp.le
      nlinarith
    have hprod_lo : (510 / 512 : ℝ) * (gsSqR B_LLL j.val / ((pv : ℝ) ^ 2 * det2m)) * D_scale ≤
        (511 / 512 : ℝ) * ((D_j j.val : ℝ) / (2 : ℝ) ^ dShift) := by
      have hcoeff : (510 / 512 : ℝ) ≤ (511 / 512 : ℝ) * (1 - (2 : ℝ) ^ (-192 : ℤ)) := by linarith
      have hgs_nn : 0 ≤ gsSqR B_LLL j.val / ((pv : ℝ) ^ 2 * det2m) := div_nonneg (gsSqR_pos hB_det j.val).le (by positivity)
      calc _ ≤ (511 / 512 : ℝ) * (1 - (2 : ℝ) ^ (-192 : ℤ)) * (gsSqR B_LLL j.val / ((pv : ℝ) ^ 2 * det2m)) * D_scale :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hgs_nn) hDs_pos.le
        _ = (511 / 512 : ℝ) * ((1 - (2 : ℝ) ^ (-192 : ℤ)) * (gsSqR B_LLL j.val / (2 : ℝ) ^ (2 * sp))) * ((2 : ℝ) ^ 384 / (2 : ℝ) ^ dShift) := by
            dsimp only [D_scale]; field_simp [hp_pos.ne', hdet_pos.ne', h2sp.ne', h2dsh.ne', h2384.ne']
        _ ≤ (511 / 512 : ℝ) * ((D_j j.val : ℝ) / (2 : ℝ) ^ 384) * ((2 : ℝ) ^ 384 / (2 : ℝ) ^ dShift) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDj_lo (by norm_num)) (by positivity)
        _ = _ := by field_simp [h2384.ne', h2dsh.ne']
    rw [Real.sq_sqrt (Nat.cast_nonneg _), le_div_iff₀ hDs_pos]; exact hprod_lo.trans hdb_div
  have hDb_hi : ∀ j : Fin m, (r j) ^ 2 / D_scale ≤ (602 / 100 : ℝ) ^ 2 := fun j => by
    have herr_sm : (8 : ℝ) ^ j.val / (2 : ℝ) ^ 384 ≤ (2 : ℝ) ^ (-192 : ℤ) := by
      have h8 : (8 : ℝ) ^ j.val ≤ (2 : ℝ) ^ 192 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact (div_le_div_of_nonneg_right h8 h2384.le).trans_eq (by
        rw [← zpow_natCast (2 : ℝ) 192, ← zpow_natCast (2 : ℝ) 384, ← zpow_sub₀ (by norm_num)]; congr 1)
    have hDj_hi : (D_j j.val : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + (2 : ℝ) ^ (-192 : ℤ)) * (gsSqR B_LLL j.val / (2 : ℝ) ^ (2 * sp)) := by
      have := (abs_le.mp (hD_err j.val j.isLt)).2
      have hnn : 0 ≤ gsSqR B_LLL j.val / (2 : ℝ) ^ (2 * sp) := div_nonneg (gsSqR_pos hB_det j.val).le h2sp.le; nlinarith
    have hdb_le : (D_b j : ℝ) ≤ (D_j j.val : ℝ) / (2 : ℝ) ^ dShift := by
      rw [le_div_iff₀ h2dsh]; exact_mod_cast Nat.div_mul_le_self (D_j j.val) (2 ^ dShift)
    rw [Real.sq_sqrt (Nat.cast_nonneg _), div_le_iff₀ hDs_pos]
    calc (D_b j : ℝ) ≤ ((D_j j.val : ℝ) / (2 : ℝ) ^ 384) * ((2 : ℝ) ^ 384 / (2 : ℝ) ^ dShift) :=
          hdb_le.trans_eq (by field_simp [h2384.ne', h2dsh.ne'])
      _ ≤ (1 + (2 : ℝ) ^ (-192 : ℤ)) * (gsSqR B_LLL j.val / (2 : ℝ) ^ (2 * sp)) * ((2 : ℝ) ^ 384 / (2 : ℝ) ^ dShift) :=
          mul_le_mul_of_nonneg_right hDj_hi (by positivity)
      _ ≤ (1 + (2 : ℝ) ^ (-192 : ℤ)) * (((pv : ℝ) ^ 2 * (60089 / 10000 : ℝ) ^ 2 * det2m) / (2 : ℝ) ^ (2 * sp)) *
            ((2 : ℝ) ^ 384 / (2 : ℝ) ^ dShift) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hD_bmax j.val j.isLt) h2sp.le) (by positivity)) (by positivity)
      _ = (1 + (2 : ℝ) ^ (-192 : ℤ)) * (60089 / 10000 : ℝ) ^ 2 * D_scale := by
          dsimp only [D_scale]; field_simp [h2sp.ne', h2dsh.ne']
      _ ≤ (602 / 100 : ℝ) ^ 2 * D_scale := mul_le_mul_of_nonneg_right (by nlinarith) hDs_pos.le
  set t : ℝ := s_l / Real.sqrt D_scale
  have ht_pos : 0 < t := div_pos hs_pos (Real.sqrt_pos.mpr hDs_pos)
  set s0Cap : ℝ := if m ≤ 52 then 27 / 16 else 23 / 16
  set tSqMax : ℝ := if m ≤ 52 then 730 else 530
  set logMax : ℝ := if m ≤ 52 then 476 / 100 else 453 / 100
  have ht_sq_le : t ^ 2 ≤ tSqMax := by
    have hs0_hiR : (s0Fp32 : ℝ) / (2 : ℝ) ^ 32 ≤ s0Cap := by
      rw [div_le_iff₀ (by positivity)]
      by_cases hm52 : m ≤ 52
      · simp only [s0Cap, hm52, ↓reduceIte] at hs_hi ⊢
        calc (s0Fp32 : ℝ) ≤ ((27 * 2 ^ 28 : Nat) : ℝ) := by exact_mod_cast hs_hi.le
          _ = (27 / 16 : ℝ) * (2 : ℝ) ^ 32 := by push_cast; norm_num
      · simp only [s0Cap, hm52, ↓reduceIte] at hs_hi ⊢
        calc (s0Fp32 : ℝ) ≤ ((23 * 2 ^ 28 : Nat) : ℝ) := by exact_mod_cast hs_hi.le
          _ = (23 / 16 : ℝ) * (2 : ℝ) ^ 32 := by push_cast; norm_num
    have hexact_le : exact ≤ 128 * ((pv : ℝ) / (2 : ℝ) ^ sp) ^ 2 *
        s0Cap ^ 2 * det2m * (2 : ℝ) ^ 32 := by
      dsimp only [exact]
      have hsq := pow_le_pow_left₀ (by positivity) hs0_hiR 2
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 128 * ((pv : ℝ) / (2 : ℝ) ^ sp) ^ 2)) (by positivity : (0 : ℝ) ≤ det2m * (2 : ℝ) ^ 32)
      linarith
    have hpow_le : (2 : ℝ) ^ (2 * (topShift - d.shift)) / (2 : ℝ) ^ (Lf - l) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hR : (2 : ℝ) ^ (2 * (topShift - d.shift)) ≤ (2 : ℝ) ^ ((Lf - l) + 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hexp_b
      rwa [pow_succ'] at hR
    set raw := (sTop * 2 ^ (352 + 2 * (topShift - d.shift))) / 2 ^ (dShift + (Lf - l))
    have hraw_R : (raw : ℝ) ≤ (sTop : ℝ) * (2 : ℝ) ^ (352 + 2 * (topShift - d.shift)) / (2 : ℝ) ^ (dShift + (Lf - l)) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self _ _
    have hcs_eq_or : (csSq : ℝ) ≤ (361 / 400 : ℝ) * (raw : ℝ) ∨ csSq = 1 := by
      dsimp only [csSq, levelCsSqModel]
      cases le_total 1 ((361 * raw) / 400) with
      | inl h1 =>
        left; rw [max_eq_right h1]
        have hR : (((361 * raw) / 400 : Nat) : ℝ) * 400 ≤ 361 * (raw : ℝ) := by exact_mod_cast Nat.div_mul_le_self (361 * raw) 400
        linarith
      | inr h1 => right; exact max_eq_left h1
    rw [div_pow, Real.sq_sqrt hDs_pos.le]
    have hcs_sl : s_l ^ 2 = (csSq : ℝ) / c ^ 2 := by dsimp only [s_l]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hcs_sl, div_div, div_le_iff₀ (by positivity)]
    rcases hcs_eq_or with hcs_le | hcs1
    · have hsc_div : (csSq : ℝ) ≤ c ^ 2 * (raw : ℝ) := by dsimp only [c]; linarith
      have hcoef_le : (1001 / 1000 : ℝ) * 128 * s0Cap ^ 2 * 2 ≤ tSqMax := by
        dsimp only [s0Cap, tSqMax]; split_ifs <;> norm_num
      calc (csSq : ℝ) ≤ c ^ 2 * (raw : ℝ) := hsc_div
        _ ≤ c ^ 2 * ((sTop : ℝ) * (2 : ℝ) ^ (352 + 2 * (topShift - d.shift)) / (2 : ℝ) ^ (dShift + (Lf - l))) :=
            mul_le_mul_of_nonneg_left hraw_R (sq_nonneg c)
        _ ≤ c ^ 2 * (((1001 / 1000 : ℝ) * (128 * ((pv : ℝ) / (2 : ℝ) ^ sp) ^ 2 *
              s0Cap ^ 2 * det2m * (2 : ℝ) ^ 32)) *
              (2 : ℝ) ^ (352 + 2 * (topShift - d.shift)) / (2 : ℝ) ^ (dShift + (Lf - l))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hsTop_b.2.trans (mul_le_mul_of_nonneg_left hexact_le (by norm_num))) (by positivity))
              (by positivity)) (sq_nonneg c)
        _ = ((1001 / 1000 : ℝ) * 128 * s0Cap ^ 2 *
              ((2 : ℝ) ^ (2 * (topShift - d.shift)) / (2 : ℝ) ^ (Lf - l))) *
              (c ^ 2 * D_scale) := by
            dsimp only [D_scale]
            have hsp2 : ((2 : ℝ) ^ sp) ^ 2 = (2 : ℝ) ^ (2 * sp) := by rw [← pow_mul, mul_comm]
            rw [div_pow (pv : ℝ), hsp2, pow_add (2 : ℝ) dShift (Lf - l),
              show (2 : ℝ) ^ (352 + 2 * (topShift - d.shift)) = (2 : ℝ) ^ 352 * (2 : ℝ) ^ (2 * (topShift - d.shift)) from pow_add _ _ _,
              show (2 : ℝ) ^ 384 = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 352 by rw [← pow_add]]
            field_simp [h2sp.ne', h2dsh.ne', (by positivity : (2 : ℝ) ^ (Lf - l) ≠ 0)]
        _ ≤ ((1001 / 1000 : ℝ) * 128 * s0Cap ^ 2 * 2) * (c ^ 2 * D_scale) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by dsimp only [s0Cap]; split_ifs <;> norm_num)) (by positivity)
        _ ≤ tSqMax * (c ^ 2 * D_scale) := mul_le_mul_of_nonneg_right hcoef_le (by positivity)
    · have hDs_ge1 : (1 : ℝ) ≤ D_scale := by
        have h0 := hDb_hi ⟨0, by omega⟩
        have hdb512 : (512 : ℝ) ≤ (r ⟨0, by omega⟩) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]; exact_mod_cast hDb_ge ⟨0, by omega⟩
        rw [div_le_iff₀ hDs_pos] at h0; nlinarith
      rw [hcs1, Nat.cast_one]; dsimp only [c, tSqMax]; split_ifs <;> nlinarith
  have hprod_ge : (510 / 512 : ℝ) ^ m / (pv : ℝ) ^ 2 ≤ ∏ j : Fin m, (r j) ^ 2 / D_scale := by
    calc (510 / 512 : ℝ) ^ m / (pv : ℝ) ^ 2
        = (510 / 512 : ℝ) ^ m * ((∏ i ∈ Finset.range m, gsSqR B_LLL i) / ((pv : ℝ) ^ 2 * det2m) ^ m) := by
          rw [hprod, mul_pow, ← pow_mul, show 2 * m = 2 * (m - 1) + 2 by omega, pow_add]
          field_simp [hp_pos.ne', hdet_pos.ne']
      _ = ∏ j : Fin m, ((510 / 512 : ℝ) * (gsSqR B_LLL j.val / ((pv : ℝ) ^ 2 * det2m))) := by
          rw [← Fin.prod_univ_eq_prod_range, show ((pv : ℝ) ^ 2 * det2m) ^ m = ∏ _j : Fin m, ((pv : ℝ) ^ 2 * det2m) by
            rw [Finset.prod_const, Finset.card_fin], ← Finset.prod_div_distrib,
            show (510 / 512 : ℝ) ^ m = ∏ _j : Fin m, (510 / 512 : ℝ) by rw [Finset.prod_const, Finset.card_fin],
            ← Finset.prod_mul_distrib]
      _ ≤ ∏ j : Fin m, (r j) ^ 2 / D_scale :=
          Finset.prod_le_prod₀ (fun j _ => mul_nonneg (by norm_num) (div_nonneg (gsSqR_pos hB_det j.val).le (by positivity)))
            (fun j _ => hDb_lo j)
  set B_ub : ℝ := (2 : ℝ) / c * (602 / 100 : ℝ)
  have ht_log_le : max (Real.logb 2 t) (Real.logb 2 B_ub) ≤ logMax := by
    have hlogMax : Real.logb 2 tSqMax ≤ 2 * logMax := by
      dsimp only [tSqMax, logMax]
      split_ifs
      · have hp : (730 : ℝ) ^ (50 : ℕ) ≤ (2 : ℝ) ^ (476 : ℕ) := by exact_mod_cast (by decide : 730 ^ 50 ≤ 2 ^ 476)
        have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hp
        rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hl
        push_cast at hl; linarith
      · have hp : (530 : ℝ) ^ (50 : ℕ) ≤ (2 : ℝ) ^ (453 : ℕ) := by exact_mod_cast (by decide : 530 ^ 50 ≤ 2 ^ 453)
        have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hp
        rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hl
        push_cast at hl; linarith
    have ht_le : Real.logb 2 t ≤ logMax := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (sq_pos_of_pos ht_pos) ht_sq_le
      rw [Real.logb_pow] at h1; push_cast at h1; linarith only [h1, hlogMax]
    have hB_le : Real.logb 2 B_ub ≤ logMax := by
      have hB_le_sq : B_ub ^ 2 ≤ tSqMax := by dsimp only [B_ub, c, tSqMax]; split_ifs <;> norm_num
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (sq_pos_of_pos (by dsimp only [B_ub, c]; positivity)) hB_le_sq
      rw [Real.logb_pow] at h1
      have hB_comb : (2 : ℝ) * Real.logb 2 B_ub ≤ 2 * logMax := by
        calc (2 : ℝ) * Real.logb 2 B_ub ≤ Real.logb 2 tSqMax := by simpa only [Nat.cast_ofNat] using h1
          _ ≤ 2 * logMax := hlogMax
      linarith only [hB_comb]
    exact max_le ht_le hB_le
  have hsum_le :
      Real.logb 2 (s_l ^ m / ∏ j : Fin m, r j) +
      (∑ j : Fin m, max 0 (Real.logb 2 (r j / ((c / 2) * s_l)))) ≤
      (logMax + 3 / 1000 : ℝ) * (m : ℝ) + Real.logb 2 (pv : ℝ) := by
    let rhoT : Fin m → ℝ := fun j => r j / Real.sqrt D_scale
    have hrho_pos : ∀ j, 0 < rhoT j := fun j => div_pos (hr_pos j) (Real.sqrt_pos.mpr hDs_pos)
    have hrho_le : ∀ j, rhoT j ≤ 602 / 100 := fun j => by
      have h1 : (rhoT j) ^ 2 ≤ (602 / 100 : ℝ) ^ 2 := by
        dsimp only [rhoT]; rw [div_pow, Real.sq_sqrt hDs_pos.le]; exact hDb_hi j
      nlinarith [hrho_pos j]
    have hprod_rho : (510 / 512 : ℝ) ^ m / (pv : ℝ) ^ 2 ≤ (∏ j : Fin m, rhoT j) ^ 2 := by
      rw [← Finset.prod_pow]
      have heq : ∏ j : Fin m, (rhoT j) ^ 2 = ∏ j : Fin m, (r j) ^ 2 / D_scale :=
        Finset.prod_congr rfl fun j _ => by dsimp only [rhoT]; rw [div_pow, Real.sq_sqrt hDs_pos.le]
      rw [heq]; exact hprod_ge
    have hlog_prod : -(3 / 1000 : ℝ) * (m : ℝ) - Real.logb 2 (pv : ℝ) ≤ Real.logb 2 (∏ j : Fin m, rhoT j) := by
      have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hprod_rho
      rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow, Real.logb_pow, Real.logb_pow] at h1
      push_cast at h1
      have h510 : -(6 / 1000 : ℝ) ≤ Real.logb 2 (510 / 512 : ℝ) := by
        have hp : (1 / (2 : ℝ)) ^ (6 : ℕ) ≤ (510 / 512 : ℝ) ^ (1000 : ℕ) := by
          rw [div_pow, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          exact_mod_cast (by decide : 512 ^ 1000 ≤ 510 ^ 1000 * 2 ^ 6)
        have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hp
        rw [Real.logb_pow, Real.logb_pow, one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at hl
        push_cast at hl; linarith
      nlinarith
    have hrew1 : Real.logb 2 (s_l ^ m / ∏ j : Fin m, r j) =
        (m : ℝ) * Real.logb 2 t - Real.logb 2 (∏ j : Fin m, rhoT j) := by
      have hrat : s_l ^ m / ∏ j : Fin m, r j = t ^ m / ∏ j : Fin m, rhoT j := by
        dsimp only [t, rhoT]
        rw [div_pow (s_l) (Real.sqrt D_scale) m, Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
        exact (div_div_div_cancel_right₀ (pow_pos (Real.sqrt_pos.mpr hDs_pos) m).ne' (s_l ^ m) (∏ j : Fin m, r j)).symm
      rw [hrat, Real.logb_div (pow_ne_zero m ht_pos.ne') (Finset.prod_pos fun j _ => hrho_pos j).ne', Real.logb_pow]
    have hrew2 : ∑ j : Fin m, max 0 (Real.logb 2 (r j / ((c / 2) * s_l))) ≤
        (m : ℝ) * max 0 (Real.logb 2 (B_ub / t)) := by
      calc _ ≤ ∑ _j : Fin m, max 0 (Real.logb 2 (B_ub / t)) :=
            Finset.sum_le_sum fun j _ => max_le_max_left 0 <|
              Real.logb_le_logb_of_le (b := 2) (by norm_num) (div_pos (hr_pos j) (by positivity)) <| by
                have h1 : r j / ((c / 2) * s_l) = ((2 : ℝ) / c * rhoT j) / t := by
                  dsimp only [rhoT, t]; field_simp [(Real.sqrt_pos.mpr hDs_pos).ne', hs_pos.ne', (by norm_num : c ≠ 0)]
                rw [h1]
                exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hrho_le j) (by positivity)) ht_pos.le
        _ = (m : ℝ) * max 0 (Real.logb 2 (B_ub / t)) := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hmax_comb : Real.logb 2 t + max 0 (Real.logb 2 (B_ub / t)) ≤ logMax := by
      have hdiv_eq : Real.logb 2 (B_ub / t) = Real.logb 2 B_ub - Real.logb 2 t :=
        Real.logb_div (by dsimp only [B_ub, c]; positivity) ht_pos.ne'
      rw [hdiv_eq]
      cases le_total 0 (Real.logb 2 B_ub - Real.logb 2 t) with
      | inl h =>
        rw [max_eq_right h]
        have hB : Real.logb 2 B_ub ≤ logMax := (le_max_right _ _).trans ht_log_le
        linarith
      | inr h =>
        rw [max_eq_left h]
        have ht' : Real.logb 2 t ≤ logMax := (le_max_left _ _).trans ht_log_le
        linarith
    rw [hrew1]; nlinarith
  have hlogc_le : Real.logb 2 c ≤ -(74 / 1000 : ℝ) := by
    have hp : (19 / 20 : ℝ) ^ (1000 : ℕ) ≤ (1 / (2 : ℝ)) ^ (74 : ℕ) := by
      rw [div_pow, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast (by decide : 19 ^ 1000 * 2 ^ 74 ≤ 20 ^ 1000)
    have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hp
    rw [Real.logb_pow, Real.logb_pow, one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at hl
    push_cast at hl; dsimp only [c]; linarith
  have hlogp_le : Real.logb 2 (pv : ℝ) ≤ (if isHeavy then 143 else 24 : ℝ) := by
    cases isHeavy with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hp_mode ⊢
      have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) hp_pos (show (pv : ℝ) ≤ (2 : ℝ) ^ (24 : ℕ) by exact_mod_cast hp_mode.le)
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
    | true =>
      simp only [↓reduceIte] at hp_mode ⊢
      have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) hp_pos (show (pv : ℝ) ≤ (2 : ℝ) ^ (143 : ℕ) by exact_mod_cast hp_mode.le)
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hl
  have hB_le : (initParams M_b D_b csSq).B ≤ 64 * towerSlotWords isHeavy := by
    have hR : ((initParams M_b D_b csSq).B : ℝ) ≤ (64 * towerSlotWords isHeavy : Nat) := by
      have hcoef : Real.logb 2 c + 379 / 126 ≤ -(74 / 1000) + 379 / 126 := by linarith
      have htot := hinit.trans (add_le_add hsum_le (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg m)))
      cases isHeavy <;> by_cases hm52 : m ≤ 52
      · simp only [towerSlotWords, LIGHT_SLOT_WORDS, logMax, hm52, Bool.false_eq_true, ↓reduceIte] at htot hlogp_le ⊢
        have hm_le : (m : ℝ) ≤ 52 := by exact_mod_cast hm52
        push_cast; linarith
      · simp only [towerSlotWords, LIGHT_SLOT_WORDS, logMax, hm52, Bool.false_eq_true, ↓reduceIte] at htot hlogp_le ⊢
        have hm_le : (m : ℝ) ≤ 65 := by exact_mod_cast hm65
        push_cast; linarith
      · simp only [towerSlotWords, HEAVY_SLOT_WORDS, logMax, hm52, ↓reduceIte] at htot hlogp_le ⊢
        have hm_le : (m : ℝ) ≤ 52 := by exact_mod_cast hm52
        push_cast; linarith
      · simp only [towerSlotWords, HEAVY_SLOT_WORDS, logMax, hm52, ↓reduceIte] at htot hlogp_le ⊢
        have hm_le : (m : ℝ) ≤ 65 := by exact_mod_cast hm65
        push_cast; linarith
    exact_mod_cast hR
  change ((initParams M_b D_b csSq).B + 63) / 64 ≤ towerSlotWords isHeavy; omega

end Submission.Tower
