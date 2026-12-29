import Submission.Tower.FullBridgeCommon
import Submission.Step0.S8Svp28Mid

/-!
# Step 0 Subroutine Bridge Helpers (`FullStep0Leaf`)

Self-contained, reusable contract constructors for the Step 0 driver (`FullStep0Bridge.lean`):
1. `cholRefreshContract_of_inv` — builds `CholRefreshContract sb k lo hi` from any `FPCholeskyInvGen`
   + row-norm/size-reduction invariant (zero duplication with `GenFPLLLBridge`).
2. `sizeRedRngContract_of_inv` — builds `SizeRedRngContract sb k lo hi` from `FPCholeskyInvGen`
   + row-norm/190-bit bounds (reusing `srLoopFn_sound_gen` and `fpChol_all_fit`).
3. `fpLLLRange_step0_lo0` — clean `lo = 0` specialization of `fpLLLRange_math_spec` with
   `step0_lllMathParams` (`M_sq = 65 * 2^66`, `S1 = 2^60`, `G = fun _ => 1`).

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0

-- =====================================================================
-- Section 1: Generic Helpers for `FPCholeskyInvGen` & `fpCholRow` Fit
-- =====================================================================

private theorem fsl_gram_zero {k : Nat} (B : Fin k → Fin k → Int) {i j : Nat}
    (hi : i < k) (hj : j < k) :
    (fun a b => if ha : a < k then if hb : b < k then gramMat B ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0) i j =
      gramMat B ⟨i, hi⟩ ⟨j, hj⟩ * (2 : Int) ^ 384 := by
  simp only [hi, hj, ↓reduceDIte]

private theorem fsl_bStar_eq_of_rows_eq {k i : Nat} (hik : i ≤ k) {B1 B2 : Fin k → Fin k → Int}
    (h : ∀ r (hr : r < i), B1 ⟨r, by omega⟩ = B2 ⟨r, by omega⟩) :
    ∀ t (ht : t < i), bStar B1 t (by omega) = bStar B2 t (by omega) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t iht =>
    intro ht; funext c
    conv_lhs => rw [bStar]
    conv_rhs => rw [bStar]
    dsimp only
    rw [congrFun (h t ht) c]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    have hrt : (fun r => (B1 ⟨t, by omega⟩ r : ℚ)) = fun r => (B2 ⟨t, by omega⟩ r : ℚ) := by
      funext r; rw [congrFun (h t ht) r]
    rw [iht u.val u.isLt (by omega), hrt]

theorem fsl_fpCholeskyInvGen_congr {k i P sh2 : Nat} {alpha : ℚ} {G : Nat → ℚ}
    {B1 B2 : Fin k → Fin k → Int} {MU1 MU2 : Nat → Nat → Int} {D1 D2 : Nat → Int}
    (hinv : FPCholeskyInvGen B1 MU1 D1 i P sh2 alpha G)
    (hB : ∀ r (hr : r < i), B2 ⟨r, Nat.lt_of_lt_of_le hr hinv.hi⟩ = B1 ⟨r, Nat.lt_of_lt_of_le hr hinv.hi⟩)
    (hdet : (Matrix.of B2).det ≠ 0)
    (hMU : ∀ a < i, ∀ b < a, MU2 a b = MU1 a b)
    (hD : ∀ a < i, D2 a = D1 a) :
    FPCholeskyInvGen B2 MU2 D2 i P sh2 alpha G := by
  have hi_le : i ≤ k := hinv.hi
  have hb := fsl_bStar_eq_of_rows_eq hi_le hB
  have hgs : ∀ a (ha : a < i), gsSqS B2 a (Nat.lt_of_lt_of_le ha hi_le) sh2 =
      gsSqS B1 a (Nat.lt_of_lt_of_le ha hi_le) sh2 := fun a ha => by
    unfold gsSqS gsSqQ; rw [hb a ha]
  have hmu : ∀ a b (ha : a < i) (hb' : b < a),
      gsMuQ B2 a b (Nat.lt_of_lt_of_le ha hi_le) (by omega) =
      gsMuQ B1 a b (Nat.lt_of_lt_of_le ha hi_le) (by omega) := fun a b ha hb' => by
    unfold gsMuQ; rw [hb b (by omega)]
    have hra : (fun r => (B2 ⟨a, Nat.lt_of_lt_of_le ha hi_le⟩ r : ℚ)) =
        fun r => (B1 ⟨a, Nat.lt_of_lt_of_le ha hi_le⟩ r : ℚ) := by
      funext r; rw [congrFun (hB a ha) r]
    rw [hra]
  exact ⟨hi_le, hdet, hinv.halpha_ge, hinv.halpha_le, hinv.hG_ge1, hinv.hG_mono, hinv.hG_big,
    fun hi0 => by rw [hgs 0 hi0]; exact hinv.hlow0 hi0,
    fun a b ha hb' => by rw [hmu a b ha hb']; exact hinv.hmu a b ha hb',
    fun a ha => by rw [hgs a (by omega), hgs (a + 1) (by omega)]; exact hinv.hlov a ha,
    fun a ha => by rw [hD a ha, hgs a ha]; exact hinv.hD_err a ha,
    fun a b ha hb' => by rw [hMU a ha b hb', hmu a b ha hb']; exact hinv.hMU_err a b ha hb'⟩

private theorem fsl_rat_pow2_to_int_abs {x : Int} {e : Nat}
    (h : |(x : ℚ)| ≤ (2 : ℚ) ^ e) :
    -(2 ^ e : Int) ≤ x ∧ x ≤ (2 ^ e : Int) := by
  have hz : |x| ≤ (2 : Int) ^ e := by exact_mod_cast h
  exact abs_le.mp hz

private theorem fsl_int_pow2_lt {a b : Nat} (hab : a < b) : (2 : Int) ^ a < (2 : Int) ^ b :=
  pow_lt_pow_right₀ (by decide) hab

-- =====================================================================
-- Section 2: Reusable `CholRefreshContract` (Step 0 `sh2 = 0, G = 1`)
-- =====================================================================

/-- Invariant for `fpCholRefresh(sb, k, lo, hi)` on `m` rows (`sh2 = 0, G = fun _ => 1`).
Assumes rows `i ∈ [lo, hi)` are already size-reduced (`|μ_{i,j}| ≤ 501/1000`) and satisfy the
Siegel ratio `gsSqQ (i - 1) ≤ (136/100) * gsSqQ i`. -/
def CholRefInv (sb k m : Nat) (hmk : m ≤ k) (B_init : Fin k → Fin k → Int) (M_sq S1 : ℚ) (G : Nat → ℚ)
    (i : Nat) (s : State) : Prop :=
  let B := stateToMat sb m B_init s
  i ≤ m ∧
  (∀ r (hr : r < m) c (hc : c < k), getS s (bEntryAddr sb k r c) 4 = B ⟨r, Nat.lt_of_lt_of_le hr hmk⟩ ⟨c, hc⟩) ∧
  (Matrix.of B).det ≠ 0 ∧
  (∀ l (hl : l < k), gsSqQ B l hl ≤ M_sq) ∧
  (∀ r (hr : r < m), rowSqS B r (Nat.lt_of_lt_of_le hr hmk) 0 ≤ S1 ^ 2) ∧
  (∀ a b (ha : a < m) (hb : b < a), |gsMuQ B a b (Nat.lt_of_lt_of_le ha hmk) (by omega)| ≤ 501 / 1000) ∧
  (∀ a (ha : a + 1 < m), gsSqS B a (by omega) 0 * G a ≤ (136 / 100 : ℚ) * gsSqS B (a + 1) (by omega) 0 * G (a + 1)) ∧
  (∀ a (ha : a < m), (1 : ℚ) ≤ G a * gsSqS B a (Nat.lt_of_lt_of_le ha hmk) 0) ∧
  FPCholeskyInvGen B (fun a b => getS s (muTriAddr sb a b) 7)
    (fun a => getS s (dEntryAddr sb a) 14) i 384 0 (136 / 100) G

/-- Construct `CholRefreshContract sb k lo hi` from `LLLMathParams` (`sh2 = 0`). -/
noncomputable def cholRefreshContract_of_params {regions : MemoryRegions} {image : Image}
    {sb k m lo hi : Nat} {B_init : Fin k → Fin k → Int}
    {M_sq S1 G_sqrt L_lo_sq : ℚ} {G : Nat → ℚ}
    (mem : Step0Mem regions image sb)
    (P : LLLMathParams m 0 m 0 0 0 B_init M_sq S1 G_sqrt L_lo_sq G)
    (hhi_m : hi ≤ m) :
    CholRefreshContract sb k lo hi where
  Inv := CholRefInv sb k m P.hm_k B_init M_sq S1 G
  inv_mem := fun i s1 s2 hmem hI => by
    dsimp only [CholRefInv] at hI ⊢
    have hB : stateToMat sb m B_init s2 = stateToMat sb m B_init s1 := by
      funext r c; dsimp only [stateToMat]; split_ifs
      · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      · rfl
    have hMU : (fun a b => getS s2 (muTriAddr sb a b) 7) = fun a b => getS s1 (muTriAddr sb a b) 7 := by
      funext a b; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    have hD : (fun a => getS s2 (dEntryAddr sb a) 14) = fun a => getS s1 (dEntryAddr sb a) 14 := by
      funext a; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    rw [hB, hMU, hD]
    exact ⟨hI.1, fun r hr c hc => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]).trans (hI.2.1 r hr c hc),
      hI.2.2⟩
  step_fit := fun i s hloi hihi hI => by
    have hik : i < k := by have := P.hm_k; omega
    have him : i < m := by omega
    have hsb := mem.hsb_lt
    have hk65 := P.hk65
    have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
    set B := stateToMat sb m B_init s
    set MU0 : Nat → Nat → Int := fun a b => getS s (muTriAddr sb a b) 7
    set D0 : Nat → Int := fun a => getS s (dEntryAddr sb a) 14
    obtain ⟨_, hB_mem, hdet, hgs_le, hrowS, hmu_red, hlov_all, hlow_all, hchol⟩ := hI
    set G1 : Nat → Nat → Int := fun a b =>
      if ha : a < k then if hb : b < k then gramMat B ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0
    have hG1_eq : ∀ j < i + 1, G1 i j = rowGram4 s (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ 384 := fun j hj => by
      dsimp only [G1]; simp only [hik, show j < k by omega, ↓reduceDIte]
      rw [stateToMat_gram_eq him (by omega) P.hm_k]
    have hG1_gram : ∀ j (hj : j < i + 1), G1 i j = gramMat B ⟨i, hik⟩ ⟨j, by omega⟩ * (2 : Int) ^ (384 - 0) := fun j hj => by
      simp only [Nat.sub_zero]; exact fsl_gram_zero B hik (by omega)
    have hD0_pos : ∀ j < i, 0 < D0 j := fun j hj => by
      have herr := hchol.hD_err j hj
      have hgs_p := gsSqS_pos B hdet (by omega : j < k) 0
      have hsm : G j * (8 : ℚ) ^ j / (2 : ℚ) ^ 384 ≤ 1 / 10000 := by
        rw [div_le_div_iff₀ hP_pos (by norm_num)]
        have hmul : G j * (8 : ℚ) ^ j ≤ G k * (8 : ℚ) ^ k :=
          mul_le_mul (hchol.hG_mono j k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
            (by linarith only [hchol.hG_ge1 k])
        have hbig := hchol.hG_big
        linarith only [hmul, hbig]
      have hlo : (9999 / 10000 : ℚ) * gsSqS B j (by omega) 0 ≤ (D0 j : ℚ) / (2 : ℚ) ^ 384 := by
        have hab := (abs_le.mp herr).1
        have := mul_le_mul_of_nonneg_right hsm hgs_p.le
        linarith only [hab, this]
      have hposQ : (0 : ℚ) < (D0 j : ℚ) := by
        have : (0 : ℚ) < (D0 j : ℚ) / (2 : ℚ) ^ 384 := lt_of_lt_of_le (by positivity) hlo
        exact (div_pos_iff_of_pos_right hP_pos).mp this
      exact_mod_cast hposQ
    have hred1 := fp_cholesky_reduced_err_gen hchol hik (by decide : 0 ≤ 384)
      (fun j hj => hmu_red i j him hj)
      (fpCholRShift G1 MU0 D0 i) (fpCholMUShift G1 MU0 D0 i)
      (fun j hj => by rw [fpCholRShift_eq, hG1_gram j (by omega)]; rfl)
      (fun _ _ => rfl)
    have hR1_bnd : ∀ j (hj : j < i), |(fpCholRShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ 2 * S1 ^ 2 := fun j hj => by
      have herr := (hred1.1 j hj).1
      have hgs_j : gsSqS B j (by omega) 0 ≤ S1 ^ 2 := by
        unfold gsSqS
        have h1 : gsSqQ B j (by omega) ≤ 65 * M_sq := by linarith only [hgs_le j (by omega), P.hM_nn]
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans P.hM_S1
      have hr_le : |gsRS B i j hik (by omega) 0| ≤ S1 ^ 2 := by
        rw [gsRS_eq_mu_mul_gsSqS B hdet hik (by omega) hj 0, abs_mul,
            abs_of_pos (gsSqS_pos B hdet (by omega) 0)]
        calc _ ≤ (501 / 1000 : ℚ) * S1 ^ 2 :=
              mul_le_mul (hmu_red i j him hj) hgs_j (gsSqS_pos B hdet (by omega) 0).le (by norm_num)
          _ ≤ S1 ^ 2 := by linarith only [sq_nonneg S1]
      have hsm : G j * (8 : ℚ) ^ j / (2 : ℚ) ^ 384 ≤ 1 := by
        rw [div_le_one hP_pos]
        have hmul : G j * (8 : ℚ) ^ j ≤ G k * (8 : ℚ) ^ k :=
          mul_le_mul (hchol.hG_mono j k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
            (by linarith only [hchol.hG_ge1 k])
        have hnn : 0 ≤ G k * (8 : ℚ) ^ k := mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by positivity)
        have hbig : 10000 * (G k * (8 : ℚ) ^ k) ≤ (2 : ℚ) ^ 384 := by
          have hb := hchol.hG_big; linarith only [hb]
        calc G j * (8 : ℚ) ^ j ≤ G k * (8 : ℚ) ^ k := hmul
          _ ≤ 10000 * (G k * (8 : ℚ) ^ k) := le_mul_of_one_le_left hnn (by norm_num)
          _ ≤ (2 : ℚ) ^ 384 := hbig
      have htri : |(fpCholRShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤
          |(fpCholRShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsRS B i j hik (by omega) 0| +
          |gsRS B i j hik (by omega) 0| := by
        have h := abs_add_le ((fpCholRShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsRS B i j hik (by omega) 0)
          (gsRS B i j hik (by omega) 0)
        rwa [sub_add_cancel] at h
      have hmul2 := mul_le_mul hsm hgs_j (gsSqS_pos B hdet (by omega) 0).le (by norm_num)
      linarith only [htri, herr, hmul2, hr_le]
    have hM1_one : ∀ j (hj : j < i), |(fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ 1 := fun j hj => by
      have herr := (hred1.1 j hj).2
      have hsm : 4 * (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ 384) ≤ 1 / 1000 := by
        rw [mul_div_assoc', div_le_iff₀ hP_pos]
        have hmul : G j * (8 : ℚ) ^ j ≤ G k * (8 : ℚ) ^ k :=
          mul_le_mul (hchol.hG_mono j k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
            (by linarith only [hchol.hG_ge1 k])
        have hnn : 0 ≤ G k * (8 : ℚ) ^ k := mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by positivity)
        have hbig : 10000 * (G k * (8 : ℚ) ^ k) ≤ (2 : ℚ) ^ 384 := by
          have hb := hchol.hG_big; linarith only [hb]
        calc 4 * (G j * (8 : ℚ) ^ j)
            ≤ 10 * (G k * (8 : ℚ) ^ k) := mul_le_mul (by norm_num) hmul (mul_nonneg (by linarith only [hchol.hG_ge1 j]) (by positivity)) (by norm_num)
          _ = (1 / 1000 : ℚ) * (10000 * (G k * (8 : ℚ) ^ k)) := by ring
          _ ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ 384 := mul_le_mul_of_nonneg_left hbig (by norm_num)
      have htri : |(fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤
          |(fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B i j hik (by omega)| +
          |gsMuQ B i j hik (by omega)| := by
        have h := abs_add_le ((fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B i j hik (by omega))
          (gsMuQ B i j hik (by omega))
        rwa [sub_add_cancel] at h
      linarith only [htri, herr, hsm, hmu_red i j him hj]
    have hM1_447 : ∀ j < i, -(2 ^ 447 : Int) ≤ fpCholMUShift G1 MU0 D0 i j ∧ fpCholMUShift G1 MU0 D0 i j < 2 ^ 447 := fun j hj => by
      have h1 := hM1_one j hj
      rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at h1
      have h2 := fsl_rat_pow2_to_int_abs h1
      have h384 := fsl_int_pow2_lt (a := 384) (b := 447) (by decide)
      exact ⟨(neg_lt_neg h384).le.trans h2.1, lt_of_le_of_lt h2.2 h384⟩
    obtain ⟨hG1_fit, hT1_fit, hP1_fit, _⟩ :=
      fpChol_all_fit hchol hik P.hk65 le_rfl (by decide : 0 ≤ 384) P.hS1_ge P.hS1_le P.hGsq_ge P.hGsq_le
        (fun r hr => hrowS r (by omega)) G1 hG1_gram hR1_bnd
        (fun j hj => (hM1_one j hj).trans (one_le_pow₀ (by norm_num)))
    refine ⟨G1, MU0, D0, hG1_eq, fun _ _ _ _ => rfl, fun _ _ => rfl, hD0_pos,
      hG1_fit, hT1_fit, hP1_fit, hM1_447, ?_⟩
    intro s' hme hMU_new hD_new
    have hB_s' : stateToMat sb m B_init s' = B := by
      funext r c; dsimp only [stateToMat]; split_ifs with hrm
      · have hmul : r.val * k + c.val < 65 * 65 := by
          have h1 : (r.val + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by omega) hk65
          rw [Nat.add_mul, Nat.one_mul] at h1; have hc := c.isLt; omega
        exact (getS_congr (ptr := bEntryAddr sb k r.val c.val) (L := 4) fun w hw => hme.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
          unfold CholMod StoreRowMod muTriAddr dEntryAddr bEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_D OFF_DIVTMP
          rintro (h | h | ⟨j, hj, h⟩ | h) <;> omega)).trans
            (by dsimp only [B, stateToMat]; rw [ite_eq_left hrm])
      · dsimp only [B, stateToMat]; rw [ite_eq_right hrm]
    have hMU_old : ∀ a < i, ∀ b < a, getS s' (muTriAddr sb a b) 7 = MU0 a b := fun a ha b hb => by
      have ha_tri : a * (a - 1) / 2 + b < 2080 := by
        have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
      exact getS_congr fun w hw => hme.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
        unfold CholMod StoreRowMod muTriAddr dEntryAddr OFF_MU OFF_R_ROW OFF_D OFF_DIVTMP
        rintro (h | h | ⟨j, hj, h⟩ | h) <;> try omega
        · have hlt_idx : a * (a - 1) / 2 + b < i * (i - 1) / 2 + j := by
            have h1 : a * (a + 1) ≤ (i - 1) * i := Nat.mul_le_mul (by omega) (by omega)
            rw [Nat.mul_comm (i - 1) i] at h1
            have h2 : a * (a - 1) / 2 + a = a * (a + 1) / 2 := by
              rcases a with _ | a'
              · decide
              · obtain ⟨t, ht⟩ := (Nat.even_mul_pred_self (a' + 1)).two_dvd
                rw [show a' + 1 - 1 = a' by omega] at ht
                have h1' : (a' + 1) * (a' + 2) = 2 * (t + (a' + 1)) := by
                  calc (a' + 1) * (a' + 2) = (a' + 1) * a' + (a' + 1) * 2 := by ring
                    _ = 2 * t + (a' + 1) * 2 := by rw [ht]
                    _ = 2 * (t + (a' + 1)) := by ring
                rw [show a' + 1 - 1 = a' by omega, show a' + 1 + 1 = a' + 2 by omega,
                    ht, h1', Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
            have h3 : a * (a + 1) / 2 ≤ i * (i - 1) / 2 := Nat.div_le_div_right h1
            omega
          omega)
    have hD_old : ∀ a < i, getS s' (dEntryAddr sb a) 14 = D0 a := fun a ha =>
      getS_congr fun w hw => hme.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
        unfold CholMod StoreRowMod muTriAddr dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP
        rintro (h | h | ⟨j, hj, h⟩ | h) <;> omega)
    have hDi_err : |(getS s' (dEntryAddr sb i) 14 : ℚ) / (2 : ℚ) ^ 384 - gsSqS B i hik 0| ≤
        (G i * (8 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B i hik 0 := by
      rw [hD_new]
      by_cases hi0 : i = 0
      · subst hi0
        have h0 := fpCholRShift_eq G1 MU0 D0 0 0
        simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at h0
        rw [h0]
        change |(((if ha : 0 < k then if hb : 0 < k then gramMat B ⟨0, ha⟩ ⟨0, hb⟩ * (2 : Int) ^ 384 else 0 else 0) : Int) : ℚ) /
            (2 : ℚ) ^ 384 - gsSqS B 0 hik 0| ≤ _
        rw [dite_eq_left hik, dite_eq_left hik]
        have hgs0 : gsSqS B 0 hik 0 = (gramMat B ⟨0, hik⟩ ⟨0, hik⟩ : ℚ) := by
          unfold gsSqS; rw [pow_zero, div_one]
          have := gsR_self B hdet hik
          have hch := gsR_eq_cholesky B hik hik
          simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
          rw [← this, hch]
        rw [hgs0]
        have hrew : ((gramMat B ⟨0, hik⟩ ⟨0, hik⟩ * (2 : Int) ^ 384 : Int) : ℚ) / (2 : ℚ) ^ 384 =
            (gramMat B ⟨0, hik⟩ ⟨0, hik⟩ : ℚ) := by push_cast; field_simp
        rw [hrew, sub_self, abs_zero]
        exact mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hchol.hG_ge1 0]) (by positivity)) (by positivity))
          (hgs0 ▸ (gsSqS_pos B hdet hik 0).le)
      · have hi1 : 1 ≤ i := by omega
        have hlov_i : gsSqS B (i - 1) (by omega) 0 * G (i - 1) ≤
            (136 / 100 : ℚ) * gsSqS B i hik 0 * G i := by
          have h := hlov_all (i - 1) (by omega)
          have heq : i - 1 + 1 = i := by omega
          simpa only [heq] using h
        have hRi := hred1.2 hi1
        calc |(fpCholRShift G1 MU0 D0 i i : ℚ) / (2 : ℚ) ^ 384 - gsSqS B i hik 0|
            ≤ (71 / 100 : ℚ) * (G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B (i - 1) (by omega) 0 := hRi
          _ = (71 / 100 : ℚ) * ((8 : ℚ) ^ i / (2 : ℚ) ^ 384) * (gsSqS B (i - 1) (by omega) 0 * G (i - 1)) := by ring
          _ ≤ (71 / 100 : ℚ) * ((8 : ℚ) ^ i / (2 : ℚ) ^ 384) * ((136 / 100 : ℚ) * gsSqS B i hik 0 * G i) :=
              mul_le_mul_of_nonneg_left hlov_i (by positivity)
          _ = ((71 / 100 : ℚ) * (136 / 100 : ℚ)) * ((G i * (8 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B i hik 0) := by ring
          _ ≤ 1 * ((G i * (8 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B i hik 0) :=
              mul_le_mul_of_nonneg_right (by norm_num)
                (mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hchol.hG_ge1 i]) (by positivity)) (by positivity))
                  (gsSqS_pos B hdet hik 0).le)
          _ = _ := one_mul _
    have hchol_next : FPCholeskyInvGen B (fun a b => getS s' (muTriAddr sb a b) 7)
        (fun a => getS s' (dEntryAddr sb a) 14) (i + 1) 384 0 (136 / 100) G :=
      ⟨by omega, hdet, hchol.halpha_ge, hchol.halpha_le, hchol.hG_ge1, hchol.hG_mono, hchol.hG_big,
        fun _ => hlow_all 0 (by omega),
        fun a b ha hb => if hai : a < i then hchol.hmu a b hai hb else by
          have : a = i := by omega
          subst this; exact hmu_red a b him hb,
        fun a ha => if hai : a + 1 < i then hchol.hlov a hai else by
          have : a + 1 = i := by omega
          have h := hlov_all a (by omega); exact h,
        fun a ha => if hai : a < i then by rw [hD_old a hai]; exact hchol.hD_err a hai else by
          have : a = i := by omega
          subst this; exact hDi_err,
        fun a b ha hb => if hai : a < i then by rw [hMU_old a hai b hb]; exact hchol.hMU_err a b hai hb else by
          have : a = i := by omega
          subst this; rw [hMU_new b hb]; exact (hred1.1 b hb).2⟩
    refine ⟨by omega, fun r hr c hc => ?_, ?_⟩
    · have hmul : r * k + c < 65 * 65 := by
        have h1 : (r + 1) * k ≤ 65 * 65 := Nat.mul_le_mul (by have := P.hm_k; omega) hk65
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have heq : getS s' (bEntryAddr sb k r c) 4 = getS s (bEntryAddr sb k r c) 4 :=
        getS_congr (ptr := bEntryAddr sb k r c) (L := 4) fun w hw => hme.rdW_eq (by unfold bEntryAddr Step0.OFF_PB0; omega) (by
          unfold CholMod StoreRowMod muTriAddr dEntryAddr bEntryAddr Step0.OFF_PB0 OFF_R_ROW OFF_MU OFF_D OFF_DIVTMP
          rintro (h | h | ⟨j, hj, h⟩ | h) <;> omega)
      rw [hB_s']; exact heq.trans (hB_mem r hr c hc)
    · rw [hB_s']; exact ⟨hdet, hgs_le, hrowS, hmu_red, hlov_all, hlow_all, hchol_next⟩

-- =====================================================================
-- Section 3: Reusable `lo = 0` Step-0 `fpLLLRange` Wrapper
-- =====================================================================

/-- Convenience wrapper for `fpLLLRange_math_spec` at `lo = 0` in Step 0
(`sh2 = 0, trackPsi = 0, M_sq = 65 * 2^66, S1 = 2^60, G = fun _ => 1`). -/
theorem fpLLLRange_step0_lo0 {regions : MemoryRegions} {image : Image}
    {myBase sb k m hi maxSwaps ret : Nat} {L : Step0LLLBases} {s0 : State}
    {B_init : Fin k → Fin k → Int}
    (hslice : SliceAt image myBase (fpLLLRangeCode myBase L))
    (hL : L.SlicesOk image) (hmy : myBase + 89 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hhi_m : hi ≤ m) (hm_k : m ≤ k)
    (hdet : (Matrix.of B_init).det ≠ 0)
    (hB0_eq : stateToMat sb m B_init s0 = B_init)
    (hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ (65 : ℚ) * (2 : ℚ) ^ 66)
    (hrow0 : ∀ r (hr : r < hi) (hrk : r < k), rowSqS B_init r hrk 0 ≤ ((2 : ℚ) ^ 60) ^ 2)
    (hB190_0 : ∀ r (hr : r < hi) (hrk : r < k), ∀ c : Fin k, |(B_init ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 190)
    (hpot0 : lllPot (lllPhi (gramMat B_init)).toNat ≤ maxSwaps)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = 0#64)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 hi)
    (hx14 : s0.getReg .x14 = 0#64)
    (hx15 : s0.getReg .x15 = 0#64) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf
        ((2 * maxSwaps + hi) * LLL_ITER_CYC + 100)
        ((2 * maxSwaps + hi) * LLL_ITER_CYC + 100) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (LLLRangeMod sb k 0 hi 0) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      sf.getReg .x10 = 0#64 ∧
      LLLMathInv sb m 0 hi 0 0 0 B_init (fun _ => 0)
        ((65 : ℚ) * (2 : ℚ) ^ 66) ((2 : ℚ) ^ 60) (fun _ => 1) hi sf := by
  have hchol0 : FPCholeskyInvGen B_init (fun a b => getS s0 (muTriAddr sb a b) 7)
      (fun a => getS s0 (dEntryAddr sb a) 14) 0 384 0 (136 / 100) (fun _ => 1) :=
    ⟨Nat.zero_le k, hdet, by norm_num, by norm_num, fun _ => le_rfl, fun _ _ _ => le_rfl,
      by
        have h1 : (8 : ℚ) ^ k ≤ (8 : ℚ) ^ 65 := pow_le_pow_right₀ (by norm_num) hk65
        have h2 : (8 : ℚ) ^ 65 = (2 : ℚ) ^ 195 := by
          have : (8 : ℚ) = (2 : ℚ) ^ 3 := by norm_num
          rw [this, ← pow_mul]
        have h3 : (10000 : ℚ) ≤ (2 : ℚ) ^ 14 := by norm_num
        calc (1 : ℚ) * (8 : ℚ) ^ k * 10000 ≤ (2 : ℚ) ^ 195 * (2 : ℚ) ^ 14 := by
              rw [one_mul]; exact mul_le_mul (h2 ▸ h1) h3 (by positivity) (by positivity)
          _ = (2 : ℚ) ^ 209 := by rw [← pow_add]
          _ ≤ (2 : ℚ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide),
      fun h => absurd h (Nat.lt_irrefl 0),
      fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  obtain ⟨sf, r, hpc', hm', hcs', hout⟩ :=
    fpLLLRange_math_spec (psi_init := fun _ => 0) hslice hL hmy mem
      (step0_lllMathParams hk1 hk65 hhi_m hm_k) hB0_eq hchol0 hgs0 hrow0 hB190_0
      (fun h => absurd rfl h) hpot0 hret hpc hra hx10 hx11 hx12 hx13 hx14 hx15
  rcases hout with ⟨hx10', hInv⟩ | ⟨_, hne, _⟩
  · exact ⟨sf, by simpa only [Nat.sub_zero] using r, hpc', hm', hcs', hx10', hInv⟩
  · exact absurd rfl hne

end Submission.Tower
