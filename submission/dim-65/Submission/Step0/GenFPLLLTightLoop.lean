import Submission.Step0.GenFPLLLTight
import Submission.Step0.GenFPLLLBridge

/-!
# Tight `0.99-LLL` Loop & RV64IM-to-Math Bridge (`GenFPLLLTightLoop`)

Non-breaking tight companion to `srLoopFn_sound_gen` / `fpChol_all_fit` / `fpLLLRange_math_spec`
powered by `FPCholeskyInvTight` (`B = 37/10`, `R = 73/100`, `M = 27/20`, `B_ur = 9/2`),
covering **`M_sq ≤ 2^302` (`gsSqQ ≤ 2^302`), `S1 ≤ 2^156`, `G_hi = 2^50`, `k ≤ 65`**
with **zero RV64IM instruction changes** and **zero edits to `FPCholeskyInvGen` or `GenFPLLLBridge`**!

Uses the exact cancellation `|gsMuQ * gsRS| = gsRS^2 / gsSqS ≤ rowSqS ≤ S1^2 ≤ 2^312`
in `fpChol_all_fit_tight` (giving **`189` bits** of headroom in 14-limb `[-2^895, 2^895)`).

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common

-- =====================================================================
-- Section 1: Helpers & Tight `srLoopFn_sound_tight` (`B ≤ 2^254`)
-- =====================================================================

private theorem srState_muRow_mk' (r m : Nat → Int) (p l : Nat) :
    (SRState.mk r m p).muRow l = m l := rfl

private theorem fpCholRShift_matches_def' {k : Nat} (B : Fin k → Fin k → Int)
    (Gmat MU : Nat → Nat → Int) (D : Nat → Int) {i mode sh2 : Nat} (hi : i < k) (hmode : mode ≤ 1)
    (hG : ∀ j (hj : j < i + mode), Gmat i j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ (384 - sh2)) :
    (∀ j (hj : j < i + mode), fpCholRShift Gmat MU D i j =
      gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ (384 - sh2) -
        ∑ l ∈ Finset.range j,
          ((if j < i then MU j l else fpCholMUShift Gmat MU D i l) *
            fpCholRShift Gmat MU D i l) / ((2 : Int) ^ 384)) := fun j hj => by
  rw [fpCholRShift_eq, hG j hj]; rfl

/-- Tight `srLoopFn` soundness + `SRLoopFit` + `lllPhi` invariance (`P = 384`, `B ≤ 2^254`). -/
theorem srLoopFn_sound_tight {k m : Nat} {B0 B_init : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i sh2 trackPsi p : Nat} {alpha S1 G_sqrt M_sq : ℚ} {G : Nat → ℚ}
    (inv : FPCholeskyInvTight B0 MU D i 384 sh2 alpha G)
    (hi : i < m) (hm : m ≤ k) (hk65 : k ≤ 65)
    (hS1 : 1 ≤ S1) (hGsq_ge1 : 1 ≤ G_sqrt)
    (hP_unred : 6000 * G k * G_sqrt * (9 / 2 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ 384)
    (hM_nn : 0 ≤ M_sq) (hgs_le : ∀ l (hl : l < k), gsSqQ B0 l hl ≤ M_sq)
    (hB_entry_fit : ∀ a (ha : a < i), ∀ c : Fin k, |(B0 ⟨a, by omega⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156)
    (hS1_fit : 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1 ≤ (2 : ℚ) ^ 254)
    (hrow0_fit : ∀ c : Fin k, |(B0 ⟨i, by omega⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156)
    (hM_fit : (1 + (i : ℚ)) * M_sq ≤ ((2 : ℚ) ^ 156) ^ 2)
    (Bmat : Nat → Nat → Int) (hBmat : ∀ r (hr : r ≤ i), ∀ c (hc : c < k), Bmat r c = B0 ⟨r, by omega⟩ ⟨c, hc⟩)
    (psi psi_init : Nat → Nat)
    (hpsi_inv : trackPsi ≠ 0 → PsiInv B0 B_init psi psi_init p m)
    (sr0 : SRState) (hsr0_row : ∀ c (hc : c < k), sr0.row c = B0 ⟨i, by omega⟩ ⟨c, hc⟩)
    (hsr0_psi : trackPsi ≠ 0 → sr0.psiI = psi i)
    (hsri0 : FPSizeRedInvTight B0 B0 MU sr0.muRow i i 384 (by omega) S1 (G k) G_sqrt) :
    SRLoopFit Bmat MU psi p trackPsi k i sr0 ∧
    ∃ B_fin : Fin k → Fin k → Int,
      SameRowLat B_fin B0 ∧
      (Matrix.of B_fin).det = (Matrix.of B0).det ∧
      lllPhi (gramMat B_fin) = lllPhi (gramMat B0) ∧
      (∀ r (hr : r < k), r ≠ i → B_fin ⟨r, hr⟩ = B0 ⟨r, hr⟩) ∧
      (∃ c : Fin k → Int, (∀ j : Fin k, i < j.val → c j = 0) ∧
        ∀ r : Fin k, B_fin ⟨i, by omega⟩ r = ∑ j : Fin k, c j * B0 j r) ∧
      (∀ c (hc : c < k), (srLoopFn Bmat MU psi p trackPsi i sr0).row c = B_fin ⟨i, by omega⟩ ⟨c, hc⟩) ∧
      (∀ t (ht : t < i), |gsMuQ B_fin i t (by omega) (by omega)| ≤ 501 / 1000) ∧
      (∀ l (hl : l < k), gsSqQ B_fin l hl = gsSqQ B0 l hl) ∧
      rowSqQ B_fin i (by omega) ≤ (1 + (i : ℚ)) * M_sq ∧
      (∀ c : Fin k, |(B_fin ⟨i, by omega⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
      (∀ c < k, -(2 ^ 255 : Int) ≤ (srLoopFn Bmat MU psi p trackPsi i sr0).row c ∧
                (srLoopFn Bmat MU psi p trackPsi i sr0).row c < 2 ^ 255) ∧
      (trackPsi ≠ 0 →
        PsiInv B_fin B_init
          (fun r => if r = i then (srLoopFn Bmat MU psi p trackPsi i sr0).psiI else psi r)
          psi_init p m) := by
  have hik : i < k := by omega
  have hgo : ∀ (rem : Nat), rem ≤ i →
      ∀ (B_cur : Fin k → Fin k → Int) (sr : SRState),
        FPSizeRedInvTight B0 B_cur MU sr.muRow i rem 384 hik S1 (G k) G_sqrt →
        (∀ r (hr : r < k), r ≠ i → B_cur ⟨r, hr⟩ = B0 ⟨r, hr⟩) →
        (∀ c (hc : c < k), sr.row c = B_cur ⟨i, hik⟩ ⟨c, hc⟩) →
        (∀ c : Fin k, |(B_cur ⟨i, hik⟩ c : ℚ)| ≤ (1 + (i - rem : ℚ)) * (2 : ℚ) ^ 410) →
        (trackPsi ≠ 0 → PsiInv B_cur B_init (fun r => if r = i then sr.psiI else psi r) psi_init p m) →
        SRLoopFit Bmat MU psi p trackPsi k rem sr ∧
        ∃ B_fin : Fin k → Fin k → Int,
          SameRowLat B_fin B0 ∧
          (Matrix.of B_fin).det = (Matrix.of B0).det ∧
          lllPhi (gramMat B_fin) = lllPhi (gramMat B_cur) ∧
          (∀ r (hr : r < k), r ≠ i → B_fin ⟨r, hr⟩ = B0 ⟨r, hr⟩) ∧
          (∃ c : Fin k → Int, (∀ j : Fin k, i < j.val → c j = 0) ∧
            ∀ r : Fin k, B_fin ⟨i, hik⟩ r = ∑ j : Fin k, c j * B_cur j r) ∧
          (∀ c (hc : c < k), (srLoopFn Bmat MU psi p trackPsi rem sr).row c = B_fin ⟨i, hik⟩ ⟨c, hc⟩) ∧
          (∀ t (ht : t < i), |gsMuQ B_fin i t hik (by omega)| ≤ 501 / 1000) ∧
          (∀ l (hl : l < k), gsSqQ B_fin l hl = gsSqQ B_cur l hl) ∧
          (trackPsi ≠ 0 →
            PsiInv B_fin B_init
              (fun r => if r = i then (srLoopFn Bmat MU psi p trackPsi rem sr).psiI else psi r)
              psi_init p m) := by
    intro rem
    induction rem with
    | zero =>
      intro _ B_cur sr sri hoth hrow _ hpsi_c
      exact ⟨trivial, B_cur, sri.hlat, sri.hdet, rfl, hoth,
        ⟨fun t => if t = ⟨i, hik⟩ then 1 else 0,
          fun j hj => ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
          fun r => by
            rw [Finset.sum_eq_single ⟨i, hik⟩]
            · simp only [↓reduceIte, one_mul]
            · intro t _ hne; simp only [hne, ↓reduceIte, zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim⟩,
        hrow, fun t ht => sri.hred t (Nat.zero_le t) ht, fun _ _ => rfl, hpsi_c⟩
    | succ j ih =>
      intro hj1 B_cur sr sri hoth hrow hBc_bnd hpsi_c
      have hji : j < i := by omega
      have hj_k : j < k := by omega
      obtain ⟨hq_le, hMU_le, sri_next⟩ :=
        fp_size_reduce_step_tight inv hik (by decide) hS1 hGsq_ge1 hP_unred sri
      set q : Int := (sr.muRow j + (2 : Int) ^ 383) / (2 : Int) ^ 384
      set B_next := rowUpdate B_cur ⟨i, hik⟩ ⟨j, hj_k⟩ q
      set sr_next := srStepFn Bmat MU psi p trackPsi j sr
      have hBmat_c : ∀ r (hr : r < i), ∀ c (hc : c < k), Bmat r c = B_cur ⟨r, by omega⟩ ⟨c, hc⟩ := fun r hr c hc => by
        rw [hBmat r hr.le c hc, sri.hpref r hr]
      have hpsi_p : trackPsi ≠ 0 → 0 < p := fun htp => (hpsi_c htp).1
      have hpsi_lt : trackPsi ≠ 0 → sr.psiI < p := fun htp => by
        obtain ⟨_, _, _, _, hUpsi⟩ := hpsi_c htp
        have hri := (hUpsi i hi).1
        simpa only [↓reduceIte] using hri
      obtain ⟨hrow_n, hmu_n, hpsi_n⟩ :=
        srStepFn_eq_rowUpdate B_cur MU psi p trackPsi i j hik hj_k hji hpsi_p Bmat hBmat_c sr hrow hpsi_lt
      have hq_254 : |(q : ℚ)| ≤ (2 : ℚ) ^ 254 := hq_le.trans hS1_fit
      have hq_int := rat_pow2_to_int_abs hq_254
      have hMU_j_bnd : |(sr.muRow j : ℚ)| ≤ (2 : ℚ) ^ 638 := by
        have h1 := (hMU_le j (Nat.lt_succ_self j)).trans hS1_fit
        rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ 384), div_le_iff₀ (by positivity)] at h1
        have hpow : (2 : ℚ) ^ 254 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 638 := by rw [← pow_add]
        exact h1.trans_eq hpow
      have hMU_j_int := rat_pow2_to_int_abs hMU_j_bnd
      have hfit_j : SRStepFit Bmat MU k j sr := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h1 : (2 : Int) ^ 638 + (2 : Int) ^ 383 < (2 : Int) ^ 895 :=
            (int_pow2_add_lt (c := 639) (by decide) (by decide)).trans (int_pow2_lt (by decide))
          omega
        · have h1 := int_pow2_lt (a := 254) (b := 255) (by decide)
          omega
        · intro c hc
          have hBj : |(Bmat j c : ℚ)| ≤ (2 : ℚ) ^ 156 := by
            rw [hBmat j hji.le c hc]; exact hB_entry_fit j hji ⟨c, hc⟩
          have hprod : |((q * Bmat j c : Int) : ℚ)| ≤ (2 : ℚ) ^ 410 := by
            push_cast; rw [abs_mul]
            calc |(q : ℚ)| * |(Bmat j c : ℚ)| ≤ (2 : ℚ) ^ 254 * (2 : ℚ) ^ 156 :=
                mul_le_mul hq_254 hBj (abs_nonneg _) (by positivity)
              _ = (2 : ℚ) ^ 410 := by rw [← pow_add]
          have hprod_i := rat_pow2_to_int_abs hprod
          dsimp only [q] at hprod_i
          have hrow_c : |(sr.row c : ℚ)| ≤ (66 : ℚ) * (2 : ℚ) ^ 410 := by
            rw [hrow c hc]
            have h66 : (1 + ((i : ℚ) - ((j + 1 : Nat) : ℚ))) ≤ 66 := by
              have : (i - (j + 1) : Nat) ≤ 65 := by omega
              have hcast : ((i - (j + 1) : Nat) : ℚ) ≤ 65 := by exact_mod_cast this
              have hsub : (i : ℚ) - ((j + 1 : Nat) : ℚ) = ((i - (j + 1) : Nat) : ℚ) := (Nat.cast_sub hj1).symm
              linarith only [hcast, hsub]
            exact (hBc_bnd ⟨c, hc⟩).trans (mul_le_mul_of_nonneg_right h66 (by positivity))
          have hrow_i := rat_mul_pow2_to_int_abs hrow_c
          have h410_lt := int_pow2_lt (a := 410) (b := 447) (by decide)
          have h67_lt := int_mul_pow2_lt (c := 67) (a := 410) (b := 447) (by decide) (by decide)
          have h410_nn : (0 : Int) ≤ (2 : Int) ^ 410 := pow_nonneg (by decide) 410
          change -(66 * (2 : Int) ^ 410) ≤ sr.row c ∧ sr.row c ≤ 66 * (2 : Int) ^ 410 at hrow_i
          change 67 * (2 : Int) ^ 410 < (2 : Int) ^ 447 at h67_lt
          change -(2 ^ 447 : Int) ≤ (sr.muRow j + (2 : Int) ^ 383) / (2 : Int) ^ 384 * Bmat j c ∧
            (sr.muRow j + (2 : Int) ^ 383) / (2 : Int) ^ 384 * Bmat j c < 2 ^ 447 ∧
            -(2 ^ 447 : Int) ≤ sr.row c - (sr.muRow j + (2 : Int) ^ 383) / (2 : Int) ^ 384 * Bmat j c ∧
            sr.row c - (sr.muRow j + (2 : Int) ^ 383) / (2 : Int) ^ 384 * Bmat j c < 2 ^ 447
          have hsum_hi : sr.row c - (sr.muRow j + (2 : Int) ^ 383) / (2 : Int) ^ 384 * Bmat j c ≤ 67 * (2 : Int) ^ 410 := by
            have := add_le_add hrow_i.2 (neg_le_neg hprod_i.1)
            simpa only [sub_eq_add_neg, neg_neg, show 66 * (2 : Int) ^ 410 + (2 : Int) ^ 410 = 67 * (2 : Int) ^ 410 by ring] using this
          have hsum_lo : -(67 * (2 : Int) ^ 410) ≤ sr.row c - (sr.muRow j + (2 : Int) ^ 383) / (2 : Int) ^ 384 * Bmat j c := by
            have := add_le_add hrow_i.1 (neg_le_neg hprod_i.2)
            simpa only [sub_eq_add_neg, show -(66 * (2 : Int) ^ 410) + -(2 : Int) ^ 410 = -(67 * (2 : Int) ^ 410) by ring] using this
          exact ⟨(neg_lt_neg h410_lt).le.trans hprod_i.1, hprod_i.2.trans_lt h410_lt,
            (neg_lt_neg h67_lt).le.trans hsum_lo, hsum_hi.trans_lt h67_lt⟩
        · intro l hl
          have hMl : |(sr.muRow l : ℚ)| ≤ (2 : ℚ) ^ 638 := by
            have h1 := (hMU_le l (by omega)).trans hS1_fit
            rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ 384), div_le_iff₀ (by positivity)] at h1
            have hpow : (2 : ℚ) ^ 254 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 638 := by rw [← pow_add]
            exact h1.trans_eq hpow
          have hMUjl_abs : |(MU j l : ℚ)| ≤ (2 : ℚ) ^ 384 := by
            have hGl : G l ≤ G k := inv.hG_le l (by omega)
            have h37 : (37 / 10 : ℚ) ^ l ≤ (37 / 10 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
            have hmul : G l * (37 / 10 : ℚ) ^ l ≤ G k * (37 / 10 : ℚ) ^ k :=
              mul_le_mul hGl h37 (by positivity) (by linarith only [inv.hG_ge1 k])
            have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
            have hsm : (27 / 20 : ℚ) * (G l * (37 / 10 : ℚ) ^ l / (2 : ℚ) ^ 384) ≤ 1 / 1000 := by
              rw [mul_div_assoc', div_le_iff₀ hP_pos]
              have hnn : 0 ≤ G k * (37 / 10 : ℚ) ^ k := mul_nonneg (by linarith only [inv.hG_ge1 k]) (by positivity)
              calc (27 / 20 : ℚ) * (G l * (37 / 10 : ℚ) ^ l)
                  ≤ (27 / 20 : ℚ) * (G k * (37 / 10 : ℚ) ^ k) := mul_le_mul_of_nonneg_left hmul (by norm_num)
                _ ≤ (1 / 1000 : ℚ) * (G k * (37 / 10 : ℚ) ^ k * 10000) := by linarith only [hnn]
                _ ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ 384 := mul_le_mul_of_nonneg_left inv.hG_big (by norm_num)
            have htri := abs_add_le ((MU j l : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B0 j l (by omega) (by omega))
              (gsMuQ B0 j l (by omega) (by omega))
            rw [sub_add_cancel] at htri
            have hle1 : |(MU j l : ℚ) / (2 : ℚ) ^ 384| ≤ 1 := by
              linarith only [htri, inv.hMU_err j l hji hl, inv.hmu j l hji hl, hsm]
            rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at hle1; exact hle1
          have hprod : |((q * MU j l : Int) : ℚ)| ≤ (2 : ℚ) ^ 638 := by
            push_cast; rw [abs_mul]
            calc |(q : ℚ)| * |(MU j l : ℚ)| ≤ (2 : ℚ) ^ 254 * (2 : ℚ) ^ 384 :=
                mul_le_mul hq_254 hMUjl_abs (abs_nonneg _) (by positivity)
              _ = (2 : ℚ) ^ 638 := by rw [← pow_add]
          have hMl_i := rat_pow2_to_int_abs hMl
          have hpr_i := rat_pow2_to_int_abs hprod
          dsimp only [q] at hpr_i
          have h638_lt := int_mul_pow2_lt (c := 2) (a := 638) (b := 895) (by decide) (by decide)
          omega
      have hoth_n : ∀ r (hr : r < k), r ≠ i → B_next ⟨r, hr⟩ = B0 ⟨r, hr⟩ := fun r hr hne => by
        have hfin : (⟨r, hr⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => hne (congrArg Fin.val h)
        funext c
        change rowUpdate B_cur ⟨i, hik⟩ ⟨j, hj_k⟩ q ⟨r, hr⟩ c = B0 ⟨r, hr⟩ c
        unfold rowUpdate; rw [ite_eq_right hfin]; exact congrFun (hoth r hr hne) c
      have hBn_bnd : ∀ c : Fin k, |(B_next ⟨i, hik⟩ c : ℚ)| ≤ (1 + (i - j : ℚ)) * (2 : ℚ) ^ 410 := by
        intro c
        change |(rowUpdate B_cur ⟨i, hik⟩ ⟨j, hj_k⟩ q ⟨i, hik⟩ c : ℚ)| ≤ _
        unfold rowUpdate; simp only [↓reduceIte]
        have hBj : |(B_cur ⟨j, hj_k⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156 := by
          rw [congrFun (sri.hpref j hji) c]; exact hB_entry_fit j hji c
        have htri : |((B_cur ⟨i, hik⟩ c - q * B_cur ⟨j, hj_k⟩ c : Int) : ℚ)| ≤
            |(B_cur ⟨i, hik⟩ c : ℚ)| + |(q : ℚ)| * |(B_cur ⟨j, hj_k⟩ c : ℚ)| := by
          push_cast; rw [← abs_mul]; exact abs_sub _ _
        have hprod : |(q : ℚ)| * |(B_cur ⟨j, hj_k⟩ c : ℚ)| ≤ (2 : ℚ) ^ 410 := by
          calc _ ≤ (2 : ℚ) ^ 254 * (2 : ℚ) ^ 156 := mul_le_mul hq_254 hBj (abs_nonneg _) (by positivity)
            _ = (2 : ℚ) ^ 410 := by rw [← pow_add]
        have hbc := hBc_bnd c
        have hstep : (1 + ((i : ℚ) - ((j + 1 : Nat) : ℚ))) * (2 : ℚ) ^ 410 + (2 : ℚ) ^ 410 =
            (1 + ((i : ℚ) - (j : ℚ))) * (2 : ℚ) ^ 410 := by
          push_cast; ring
        calc |((B_cur ⟨i, hik⟩ c - q * B_cur ⟨j, hj_k⟩ c : Int) : ℚ)|
            ≤ |(B_cur ⟨i, hik⟩ c : ℚ)| + |(q : ℚ)| * |(B_cur ⟨j, hj_k⟩ c : ℚ)| := htri
          _ ≤ (1 + ((i : ℚ) - ((j + 1 : Nat) : ℚ))) * (2 : ℚ) ^ 410 + (2 : ℚ) ^ 410 := add_le_add hbc hprod
          _ = (1 + ((i : ℚ) - (j : ℚ))) * (2 : ℚ) ^ 410 := hstep
      have hsri_n : FPSizeRedInvTight B0 B_next MU sr_next.muRow i j 384 hik S1 (G k) G_sqrt := by
        refine ⟨sri_next.hrem, sri_next.hlat, sri_next.hdet, sri_next.hpref, sri_next.hred, sri_next.hmag, ?_⟩
        intro l hl
        have h := sri_next.herr l hl
        simp only [hl, ↓reduceIte] at h; rwa [hmu_n l hl]
      have hpsi_next : trackPsi ≠ 0 → PsiInv B_next B_init (fun r => if r = i then sr_next.psiI else psi r) psi_init p m := by
        intro htp
        exact PsiInv.rowUpdate q (hpsi_c htp) hi (by omega : j < m) (by omega : i ≠ j)
          (psi_next := fun r => if r = i then sr_next.psiI else psi r)
          (fun r _ hne => by simp only [hne, ↓reduceIte])
          (by simp only [↓reduceIte]; exact (hpsi_n htp).1)
          (by simp only [↓reduceIte, show ¬(j = i) by omega]; exact (hpsi_n htp).2)
      obtain ⟨hfit_rest, B_fin, hlat_f, hdet_f, hphi_f, hoth_f, ⟨cf, hcf0, hcf⟩, hrow_f, hred_f, hgs_rest, hpsi_f⟩ :=
        ih (by omega) B_next sr_next hsri_n hoth_n hrow_n hBn_bnd hpsi_next
      have hspan_f : ∃ c : Fin k → Int, (∀ j : Fin k, i < j.val → c j = 0) ∧
          ∀ r : Fin k, B_fin ⟨i, hik⟩ r = ∑ j : Fin k, c j * B_cur j r := by
        refine ⟨fun t => cf t - cf ⟨i, hik⟩ * (if t = ⟨j, hj_k⟩ then q else 0),
          fun t ht => by
            have hne : t ≠ ⟨j, hj_k⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
            dsimp only; rw [hcf0 t ht, ite_eq_right hne]; ring,
          fun r => ?_⟩
        rw [hcf r]
        have hstep_eq : ∀ t : Fin k, B_next t r = B_cur t r - (if t = ⟨i, hik⟩ then q * B_cur ⟨j, hj_k⟩ r else 0) := by
          intro t; dsimp only [B_next, rowUpdate]; by_cases h : t = ⟨i, hik⟩
          · subst h; simp only [↓reduceIte]
          · simp only [h, ↓reduceIte, sub_zero]
        calc ∑ t : Fin k, cf t * B_next t r
            = ∑ t : Fin k, (cf t * B_cur t r - cf t * (if t = ⟨i, hik⟩ then q * B_cur ⟨j, hj_k⟩ r else 0)) :=
              Finset.sum_congr rfl fun t _ => by rw [hstep_eq t]; ring
          _ = (∑ t : Fin k, cf t * B_cur t r) - cf ⟨i, hik⟩ * (q * B_cur ⟨j, hj_k⟩ r) := by
              rw [Finset.sum_sub_distrib]; congr 1
              rw [Finset.sum_eq_single ⟨i, hik⟩]
              · simp only [↓reduceIte]
              · intro t _ hne; simp only [hne, ↓reduceIte, mul_zero]
              · intro h; exact (h (Finset.mem_univ _)).elim
          _ = (∑ t : Fin k, cf t * B_cur t r) - ∑ t : Fin k, cf ⟨i, hik⟩ * (if t = ⟨j, hj_k⟩ then q else 0) * B_cur t r := by
              congr 1; symm; rw [Finset.sum_eq_single ⟨j, hj_k⟩]
              · simp only [↓reduceIte]; ring
              · intro t _ hne; simp only [hne, ↓reduceIte, mul_zero, zero_mul]
              · intro h; exact (h (Finset.mem_univ _)).elim
          _ = ∑ t : Fin k, (cf t - cf ⟨i, hik⟩ * (if t = ⟨j, hj_k⟩ then q else 0)) * B_cur t r := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
      have hdet_c : (Matrix.of B_cur).det ≠ 0 := by rw [sri.hdet]; exact inv.hdet
      have hphi_step : lllPhi (gramMat B_next) = lllPhi (gramMat B_cur) := lllPhi_rowUpdate B_cur hji hik q
      have hgs_step : ∀ l (hl : l < k), gsSqQ B_next l hl = gsSqQ B_cur l hl :=
        fun l hl => gsSqQ_rowUpdate_eq B_cur hdet_c hji hik q l hl
      exact ⟨⟨hfit_j, hfit_rest⟩, B_fin, hlat_f, hdet_f, hphi_f.trans hphi_step, hoth_f, hspan_f, hrow_f, hred_f,
        fun l hl => (hgs_rest l hl).trans (hgs_step l hl), hpsi_f⟩
  have hB0_bnd : ∀ c : Fin k, |(B0 ⟨i, hik⟩ c : ℚ)| ≤ (1 + (i - i : ℚ)) * (2 : ℚ) ^ 410 := by
    intro c
    have h156 : (2 : ℚ) ^ 156 ≤ (2 : ℚ) ^ 410 := pow_le_pow_right₀ (by norm_num) (by decide)
    have hrew : (1 + (i - i : ℚ)) * (2 : ℚ) ^ 410 = (2 : ℚ) ^ 410 := by ring
    rw [hrew]; exact (hrow0_fit c).trans h156
  have hpsi0' : trackPsi ≠ 0 → PsiInv B0 B_init (fun r => if r = i then sr0.psiI else psi r) psi_init p m := by
    intro htp
    have hfun : (fun r => if r = i then sr0.psiI else psi r) = psi := by
      funext r; by_cases hr : r = i
      · subst hr; simp only [↓reduceIte]; exact hsr0_psi htp
      · simp only [hr, ↓reduceIte]
    rw [hfun]; exact hpsi_inv htp
  obtain ⟨hfit, B_fin, hlat, hdet, hphi, hoth, hspan_f, hrow_f, hred_f, hgs_eq, hpsi_f⟩ :=
    hgo i le_rfl B0 sr0 hsri0 (fun _ _ _ => rfl) hsr0_row hB0_bnd hpsi0'
  have hrowSq_fin : rowSqQ B_fin i hik ≤ (1 + (i : ℚ)) * M_sq :=
    rowSqQ_reduced_le B_fin (by rw [hdet]; exact inv.hdet) hik hM_nn
      (fun l hl => by rw [hgs_eq l hl]; exact hgs_le l hl) hred_f
  have hfin_156 : ∀ c : Fin k, |(B_fin ⟨i, hik⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156 := fun c =>
    entry_abs_le_of_rowSqQ B_fin hik (by positivity) (hrowSq_fin.trans hM_fit) c
  have hfin_fit : ∀ c < k, -(2 ^ 255 : Int) ≤ (srLoopFn Bmat MU psi p trackPsi i sr0).row c ∧
      (srLoopFn Bmat MU psi p trackPsi i sr0).row c < 2 ^ 255 := by
    intro c hc
    rw [hrow_f c hc]
    have h2 := rat_pow2_to_int_abs (hfin_156 ⟨c, hc⟩)
    have h156_lt := int_pow2_lt (a := 156) (b := 255) (by decide)
    omega
  exact ⟨hfit, B_fin, hlat, hdet, hphi, hoth, hspan_f, hrow_f, hred_f, hgs_eq, hrowSq_fin, hfin_156, hfin_fit, hpsi_f⟩

-- =====================================================================
-- Section 2: Tight `fpChol_all_fit_tight` (189 bits headroom!)
-- =====================================================================

/-- Tight 14-limb (`[-2^895, 2^895)`) Cholesky fit bounds for `S1 ≤ 2^156` using the exact
cancellation `|gsMuQ * gsRS| = gsRS^2 / gsSqS ≤ rowSqS ≤ S1^2` (`|trm| ≤ 2^699`, `66 * 2^699 < 2^895`). -/
theorem fpChol_all_fit_tight {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    {i mode sh2 : Nat} {alpha S1 : ℚ} {G : Nat → ℚ}
    (inv : FPCholeskyInvTight B MU D i 384 sh2 alpha G)
    (hi : i < k) (hk65 : k ≤ 65) (hmode : mode ≤ 1) (hsh2 : sh2 ≤ 384)
    (hS1_ge : 1 ≤ S1) (hS1_le : S1 ≤ (2 : ℚ) ^ 156)
    (hrows : ∀ r (hr : r ≤ i), rowSqS B r (by omega) sh2 ≤ S1 ^ 2)
    (hgsS_le : ∀ l (hl : l < i), gsSqS B l (by omega) sh2 ≤ S1 ^ 2)
    (Gmat : Nat → Nat → Int)
    (hGmat : ∀ j (hj : j < i + mode), Gmat i j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ (384 - sh2))
    (hR_err : ∀ j (hj : j < i), |(fpCholRShift Gmat MU D i j : ℚ) / (2 : ℚ) ^ 384 - gsRS B i j hi (by omega) sh2| ≤ gsSqS B j (by omega) sh2)
    (hM_diff : ∀ j (hj : j < i), |(fpCholMUShift Gmat MU D i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B i j hi (by omega)| ≤ 1)
    (hM_abs : ∀ j (hj : j < i), |(fpCholMUShift Gmat MU D i j : ℚ) / (2 : ℚ) ^ 384| ≤ (2 : ℚ) ^ 255) :
    (∀ j < i + mode, -(2 ^ 895 : Int) ≤ Gmat i j ∧ Gmat i j < 2 ^ 895) ∧
    (∀ j < i + mode, ∀ l < j,
      let fac := if j < i then MU j l else fpCholMUShift Gmat MU D i l;
      let trm := (fac * fpCholRShift Gmat MU D i l) / (2 : Int) ^ FP_P;
      -(2 ^ 895 : Int) ≤ trm ∧ trm < 2 ^ 895) ∧
    (∀ j < i + mode, ∀ l ≤ j,
      -(2 ^ 895 : Int) ≤ fpCholPart Gmat MU D i j l ∧ fpCholPart Gmat MU D i j l < 2 ^ 895) ∧
    (∀ j < i,
      -(2 ^ 895 : Int) ≤ fpCholMUShift Gmat MU D i j ∧ fpCholMUShift Gmat MU D i j < 2 ^ 895) := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  have hS1_sq : S1 ^ 2 ≤ (2 : ℚ) ^ 312 := by
    calc S1 ^ 2 ≤ ((2 : ℚ) ^ 156) ^ 2 := pow_le_pow_left₀ (by linarith only [hS1_ge]) hS1_le 2
      _ = (2 : ℚ) ^ 312 := by rw [← pow_mul]
  have hG_abs : ∀ j (hj : j < i + mode), -(2 ^ 696 : Int) ≤ Gmat i j ∧ Gmat i j ≤ 2 ^ 696 := by
    intro j hj
    have hq : |(Gmat i j : ℚ) / (2 : ℚ) ^ 384| ≤ (2 : ℚ) ^ 312 := by
      rw [hGmat j hj, gram_shift_div_pow hsh2]
      exact (gramMat_div_pow_abs_le B hi (by omega) (by linarith only [hS1_ge]) (hrows i le_rfl) (hrows j (by omega))).trans hS1_sq
    rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at hq
    have hpow : (2 : ℚ) ^ 312 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 696 := by rw [← pow_add]
    exact rat_pow2_to_int_abs (hq.trans_eq hpow)
  have hMU_stat : ∀ a b (ha : a < i) (hb : b < a), |(MU a b : ℚ) / (2 : ℚ) ^ 384| ≤ 1 := by
    intro a b ha hb
    have hGb : G b ≤ G k := inv.hG_le b (by omega)
    have h37 : (37 / 10 : ℚ) ^ b ≤ (37 / 10 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul : G b * (37 / 10 : ℚ) ^ b ≤ G k * (37 / 10 : ℚ) ^ k :=
      mul_le_mul hGb h37 (by positivity) (by linarith only [inv.hG_ge1 k])
    have hsm : (27 / 20 : ℚ) * (G b * (37 / 10 : ℚ) ^ b / (2 : ℚ) ^ 384) ≤ 1 / 1000 := by
      rw [mul_div_assoc', div_le_iff₀ hP_pos]
      have hnn : 0 ≤ G k * (37 / 10 : ℚ) ^ k := mul_nonneg (by linarith only [inv.hG_ge1 k]) (by positivity)
      calc (27 / 20 : ℚ) * (G b * (37 / 10 : ℚ) ^ b)
          ≤ (27 / 20 : ℚ) * (G k * (37 / 10 : ℚ) ^ k) := mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ ≤ (1 / 1000 : ℚ) * (G k * (37 / 10 : ℚ) ^ k * 10000) := by linarith only [hnn]
        _ ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ 384 := mul_le_mul_of_nonneg_left inv.hG_big (by norm_num)
    have htri := abs_add_le ((MU a b : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B a b (by omega) (by omega))
      (gsMuQ B a b (by omega) (by omega))
    rw [sub_add_cancel] at htri
    linarith only [htri, inv.hMU_err a b ha hb, inv.hmu a b ha hb, hsm]
  have hTrm_abs : ∀ j (hj : j < i + mode), ∀ l (hl : l < j),
      let fac := if j < i then MU j l else fpCholMUShift Gmat MU D i l;
      let trm := (fac * fpCholRShift Gmat MU D i l) / (2 : Int) ^ FP_P;
      -(2 ^ 699 : Int) ≤ trm ∧ trm ≤ 2 ^ 699 := by
    intro j hj l hl fac trm
    have hli : l < i := by omega
    have hgs_p := gsSqS_pos B inv.hdet (by omega : l < k) sh2
    have hgs_l := hgsS_le l hli
    have hcs := gsRS_sq_le_rowSqS_mul_gsSqS B hi (by omega : l < k) sh2
    have hgsR_le : |gsRS B i l hi (by omega) sh2| ≤ S1 ^ 2 := by
      have hsq : (gsRS B i l hi (by omega) sh2) ^ 2 ≤ (S1 ^ 2) ^ 2 :=
        hcs.trans (by rw [sq]; exact mul_le_mul (hrows i le_rfl) hgs_l hgs_p.le (sq_nonneg S1))
      have h := sq_le_sq.mp hsq; rwa [abs_of_nonneg (sq_nonneg S1)] at h
    have hR_le : |(fpCholRShift Gmat MU D i l : ℚ) / (2 : ℚ) ^ 384| ≤ 2 * S1 ^ 2 := by
      have htri := abs_add_le ((fpCholRShift Gmat MU D i l : ℚ) / (2 : ℚ) ^ 384 - gsRS B i l hi (by omega) sh2)
        (gsRS B i l hi (by omega) sh2)
      rw [sub_add_cancel] at htri
      linarith only [htri, hR_err l hli, hgsR_le, hgs_l]
    have hprod_fr : |(fac : ℚ) / (2 : ℚ) ^ 384| * |(fpCholRShift Gmat MU D i l : ℚ) / (2 : ℚ) ^ 384| ≤ 4 * S1 ^ 2 := by
      dsimp only [fac]; split_ifs with hji
      · calc _ ≤ 1 * (2 * S1 ^ 2) := mul_le_mul (hMU_stat j l hji hl) hR_le (abs_nonneg _) (by norm_num)
          _ ≤ 4 * S1 ^ 2 := by linarith only [sq_nonneg S1]
      · have hf_le : |(fpCholMUShift Gmat MU D i l : ℚ) / (2 : ℚ) ^ 384| ≤ |gsMuQ B i l hi (by omega)| + 1 := by
          have ht := abs_add_le ((fpCholMUShift Gmat MU D i l : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B i l hi (by omega))
            (gsMuQ B i l hi (by omega))
          rw [sub_add_cancel] at ht; linarith only [ht, hM_diff l hli]
        have hR_e : |(fpCholRShift Gmat MU D i l : ℚ) / (2 : ℚ) ^ 384| ≤ |gsRS B i l hi (by omega) sh2| + gsSqS B l (by omega) sh2 := by
          have ht := abs_add_le ((fpCholRShift Gmat MU D i l : ℚ) / (2 : ℚ) ^ 384 - gsRS B i l hi (by omega) sh2)
            (gsRS B i l hi (by omega) sh2)
          rw [sub_add_cancel] at ht; linarith only [ht, hR_err l hli]
        have hm_gs : |gsMuQ B i l hi (by omega)| * gsSqS B l (by omega) sh2 = |gsRS B i l hi (by omega) sh2| := by
          rw [gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) hli sh2, abs_mul, abs_of_pos hgs_p]
        have hm_r : |gsMuQ B i l hi (by omega)| * |gsRS B i l hi (by omega) sh2| ≤ S1 ^ 2 := by
          have heq : |gsMuQ B i l hi (by omega)| * |gsRS B i l hi (by omega) sh2| =
              (gsRS B i l hi (by omega) sh2) ^ 2 / gsSqS B l (by omega) sh2 := by
            rw [← hm_gs, ← sq_abs]; field_simp [hgs_p.ne']; rw [← mul_pow, hm_gs]
          rw [heq, div_le_iff₀ hgs_p]
          exact hcs.trans (mul_le_mul_of_nonneg_right (hrows i le_rfl) hgs_p.le)
        calc _ ≤ (|gsMuQ B i l hi (by omega)| + 1) * (|gsRS B i l hi (by omega) sh2| + gsSqS B l (by omega) sh2) :=
              mul_le_mul hf_le hR_e (abs_nonneg _) (by positivity)
          _ = |gsMuQ B i l hi (by omega)| * |gsRS B i l hi (by omega) sh2| +
              |gsMuQ B i l hi (by omega)| * gsSqS B l (by omega) sh2 +
              |gsRS B i l hi (by omega) sh2| + gsSqS B l (by omega) sh2 := by ring
          _ ≤ 4 * S1 ^ 2 := by rw [hm_gs]; linarith only [hm_r, hgsR_le, hgs_l]
    have hfl := floor_div_pow2_err (fac * fpCholRShift Gmat MU D i l) 384
    have hprodQ : |((fac * fpCholRShift Gmat MU D i l : Int) : ℚ) / (2 : ℚ) ^ 384| ≤ (2 : ℚ) ^ 698 := by
      have hrew : ((fac * fpCholRShift Gmat MU D i l : Int) : ℚ) / (2 : ℚ) ^ 384 =
          ((fac : ℚ) / (2 : ℚ) ^ 384) * ((fpCholRShift Gmat MU D i l : ℚ) / (2 : ℚ) ^ 384) * (2 : ℚ) ^ 384 := by
        push_cast; field_simp [hP_pos.ne']
      rw [hrew, abs_mul, abs_mul, abs_of_pos hP_pos]
      calc _ ≤ (4 * S1 ^ 2) * (2 : ℚ) ^ 384 := mul_le_mul_of_nonneg_right hprod_fr hP_pos.le
        _ ≤ (4 * (2 : ℚ) ^ 312) * (2 : ℚ) ^ 384 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS1_sq (by norm_num)) hP_pos.le
        _ = (2 : ℚ) ^ 698 := by
            have h4 : (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
            rw [h4, ← pow_add, ← pow_add]
    have htrmQ : |(trm : ℚ)| ≤ (2 : ℚ) ^ 699 := by
      have hfl' : |((fac * fpCholRShift Gmat MU D i l : Int) : ℚ) / (2 : ℚ) ^ 384 - (trm : ℚ)| ≤ 1 := by
        simpa only [trm, FP_P] using hfl.le
      have h1 := abs_add_le ((trm : ℚ) - ((fac * fpCholRShift Gmat MU D i l : Int) : ℚ) / (2 : ℚ) ^ 384)
        (((fac * fpCholRShift Gmat MU D i l : Int) : ℚ) / (2 : ℚ) ^ 384)
      rw [sub_add_cancel] at h1
      have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ 698 := one_le_pow₀ (by norm_num)
      have h3 : (2 : ℚ) ^ 699 = (2 : ℚ) ^ 698 + (2 : ℚ) ^ 698 := by rw [pow_succ (2 : ℚ) 698]; ring
      rw [abs_sub_comm] at h1
      exact h1.trans ((add_le_add hfl' hprodQ).trans ((add_le_add h2 le_rfl).trans_eq h3.symm))
    exact rat_pow2_to_int_abs htrmQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj; have := hG_abs j hj; have := int_pow2_lt (a := 696) (b := 895) (by decide); omega
  · intro j hj l hl; have := hTrm_abs j hj l hl; have := int_pow2_lt (a := 699) (b := 895) (by decide); omega
  · intro j hj l hl
    unfold fpCholPart
    have hsum_abs : |∑ t ∈ Finset.range l,
        ((if j < i then MU j t else fpCholMUShift Gmat MU D i t) *
          fpCholRShift Gmat MU D i t) / ((2 : Int) ^ FP_P)| ≤ (l : Int) * (2 : Int) ^ 699 := by
      calc |∑ t ∈ Finset.range l, _| ≤ ∑ t ∈ Finset.range l, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Finset.range l, (2 : Int) ^ 699 := Finset.sum_le_sum fun t ht => by
            have ht' : t < j := lt_of_lt_of_le (Finset.mem_range.mp ht) hl
            exact abs_le.mpr (hTrm_abs j hj t ht')
        _ = (l : Int) * (2 : Int) ^ 699 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hG := hG_abs j hj
    have hS := abs_le.mp hsum_abs
    have hl65 : (l : Int) ≤ 65 := by omega
    have hl_mul : (l : Int) * (2 : Int) ^ 699 ≤ 65 * (2 : Int) ^ 699 :=
      mul_le_mul_of_nonneg_right hl65 (pow_nonneg (by decide) 699)
    have hG_lt := int_pow2_le (a := 696) (b := 699) (by decide)
    have h66_lt := int_mul_pow2_lt (c := 66) (a := 699) (b := 895) (by decide) (by decide)
    omega
  · intro j hj
    have hq := hM_abs j hj
    rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at hq
    have hpow : (2 : ℚ) ^ 255 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 639 := by rw [← pow_add]
    have hi := rat_pow2_to_int_abs (hq.trans_eq hpow)
    have h639 := int_pow2_lt (a := 639) (b := 895) (by decide)
    omega

-- =====================================================================
-- Section 3: Tight `LLLMathInvTight`, `LLLTightParams` & `fpLLLRange_tight_spec`
-- =====================================================================

/-- Tight mathematical invariant for `fpLLLRangeCode` (`sh2 = 0, trackPsi = 0`, `M_sq ≤ 2^302`). -/
def LLLMathInvTight {k : Nat} (sb m lo hi : Nat)
    (B_init : Fin k → Fin k → Int) (M_sq S1 : ℚ) (G : Nat → ℚ) (i : Nat) (s : State) : Prop :=
  let B := stateToMat sb m B_init s
  SameRowLat B B_init ∧
  |(Matrix.of B).det| = |(Matrix.of B_init).det| ∧
  (∀ r (hr : r < k), (r < lo ∨ hi ≤ r) → B ⟨r, hr⟩ = B_init ⟨r, hr⟩) ∧
  (∀ l (hl : l < k), gsSqQ B l hl ≤ M_sq) ∧
  (∀ r (hr : r < hi) (hrk : r < k), rowSqS B r hrk 0 ≤ S1 ^ 2) ∧
  (∀ r (hr : r < hi) (hrk : r < k), ∀ c : Fin k, |(B ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156) ∧
  FPCholeskyInvTight B (fun a b => getS s (muTriAddr sb a b) 7) (fun a => getS s (dEntryAddr sb a) 14)
    i 384 0 (136 / 100) G ∧
  (∀ r (hr : r < k), lo ≤ r → r < hi →
    ∃ c : Fin k → Int, (∀ j : Fin k, hi ≤ j.val → c j = 0) ∧
      ∀ t : Fin k, B ⟨r, hr⟩ t = ∑ j : Fin k, c j * B_init j t) ∧
  (∀ t, t ≤ hi → bD (gramMat B) t ≤ bD (gramMat B_init) t)

/-- Tight Step 0 `0.99-LLL` contract parameters (`M_sq ≤ 2^302`, `S1 ≤ 2^156`). -/
structure LLLTightParams {k : Nat} (m lo hi : Nat)
    (B_init : Fin k → Fin k → Int) (M_sq S1 G_sqrt L_lo_sq : ℚ) (G : Nat → ℚ) : Prop where
  hk1 : 1 ≤ k
  hk65 : k ≤ 65
  hlo_hi : lo ≤ hi
  hhi_m : hi ≤ m
  hm_k : m ≤ k
  hM_nn : 0 ≤ M_sq
  hM_le : M_sq ≤ (2 : ℚ) ^ 302
  hM_S1 : (65 : ℚ) * M_sq ≤ S1 ^ 2
  hM_156 : (65 : ℚ) * M_sq ≤ ((2 : ℚ) ^ 156) ^ 2
  hS1_ge : 1 ≤ S1
  hS1_le : S1 ≤ (2 : ℚ) ^ 156
  hGsq_ge : 1 ≤ G_sqrt
  hGsq_sq : G k ≤ G_sqrt ^ 2
  hG_const : ∀ a, lo ≤ a → G a = G lo
  hP_unred : 6000 * G k * G_sqrt * (9 / 2 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ 384
  hS1_sr : 3 * (48 / 25 : ℚ) ^ k * G_sqrt * S1 ≤ (2 : ℚ) ^ 254
  hlo_gap : ∀ (hlo0 : 0 < lo) (hlohi : lo < hi),
    (∀ B : Fin k → Fin k → Int, SameRowLat B B_init →
      (∀ r (hr : r < k), (r < lo ∨ hi ≤ r) → B ⟨r, hr⟩ = B_init ⟨r, hr⟩) →
      L_lo_sq ≤ gsSqQ B lo (by omega)) ∧
    gsSqS B_init (lo - 1) (by omega) 0 * G (lo - 1) ≤
      (136 / 100 : ℚ) * L_lo_sq * G lo

/-- Helper: build `LLLLoopContract` from `LLLTightParams` (`sh2 = 0, trackPsi = 0`). -/
noncomputable def lllTightContract {regions : MemoryRegions} {image : Image}
    {k : Nat} {sb m lo hi : Nat}
    {B_init : Fin k → Fin k → Int}
    {M_sq S1 G_sqrt L_lo_sq : ℚ} {G : Nat → ℚ}
    (mem : Step0Mem regions image sb)
    (P : LLLTightParams m lo hi B_init M_sq S1 G_sqrt L_lo_sq G) :
    LLLLoopContract sb k lo hi 0 0 where
  Inv := LLLMathInvTight sb m lo hi B_init M_sq S1 G
  pot := fun s => lllPot (lllPhi (gramMat (stateToMat sb m B_init s))).toNat
  Early := fun _ => False
  step_valid := by
    intro i s hloi hihi hInv
    have hk1 := P.hk1; have hk65 := P.hk65; have hlo_hi := P.hlo_hi
    have hhi_m := P.hhi_m; have hm_k := P.hm_k; have hsb := mem.hsb_lt
    obtain ⟨hlat, hdet_eq, hfix, hgs_le, hrowS, hB254, hchol, hspan_blk, hbD_blk⟩ := hInv
    set B0 := stateToMat sb m B_init s
    set MU0 := fun a b => getS s (muTriAddr sb a b) 7
    set D0 := fun a => getS s (dEntryAddr sb a) 14
    have hik : i < k := by omega
    have him : i < m := by omega
    have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
    have hM_S1_le : M_sq ≤ S1 ^ 2 := by linarith only [P.hM_S1, P.hM_nn]
    set G0 : Nat → Nat → Int := fun a b =>
      if ha : a < k then if hb : b < k then gramMat B0 ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0
    have hG0_eq : ∀ j < i, G0 i j = rowGram4 s (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ 384 := by
      intro j hj; dsimp only [G0]; simp only [hik, show j < k by omega, ↓reduceDIte]
      rw [stateToMat_gram_eq him (by omega) P.hm_k]
    have hG0_gram : ∀ j (hj : j < i), G0 i j = gramMat B0 ⟨i, hik⟩ ⟨j, by omega⟩ * (2 : Int) ^ (384 - 0) := by
      intro j hj; dsimp only [G0]; simp only [hik, show j < k by omega, ↓reduceDIte, Nat.sub_zero]
    have hD0_pos : ∀ j < i, 0 < D0 j := fun j hj => by
      have hgs_p := gsSqS_pos B0 hchol.hdet (by omega : j < k) 0
      have hsm : G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ 384 ≤ 1 / 10000 := by
        rw [div_le_div_iff₀ hP_pos (by norm_num)]
        have hmul := mul_le_mul (hchol.hG_le j (by omega)) (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 37 / 10) (by omega : j ≤ k))
          (by positivity) (by linarith only [hchol.hG_ge1 k])
        linarith only [hmul, hchol.hG_big]
      have hab := abs_le.mp ((hchol.hD_err j hj).trans (mul_le_mul_of_nonneg_right hsm hgs_p.le))
      have hposQ : (0 : ℚ) < (D0 j : ℚ) := (div_pos_iff_of_pos_right hP_pos).mp (by linarith only [hab.1, hgs_p])
      exact_mod_cast hposQ
    have hgsRS_bd : ∀ l (hl : l < i), |gsRS B0 i l hik (by omega) 0| ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ l * gsSqS B0 l (by omega) 0 := by
      intro l hl
      have hgs_l := gsSqS_pos B0 hchol.hdet (by omega : l < k) 0
      have hlow_l : (1 : ℚ) ≤ (136 / 100 : ℚ) ^ l * (gsSqS B0 l (by omega) 0 * G l) := by
        have hgo : ∀ m (hm : m < i), (1 : ℚ) ≤ (136 / 100 : ℚ) ^ m * (gsSqS B0 m (by omega) 0 * G m) := by
          intro m; induction m with
          | zero => intro hm; simpa only [pow_zero, one_mul, mul_comm] using hchol.hlow0 (by omega)
          | succ m ih =>
            intro hm
            have h1 := ih (by omega)
            have h2 := hchol.hlov m (by omega)
            rw [pow_succ']
            calc (1 : ℚ) ≤ (136 / 100 : ℚ) ^ m * (gsSqS B0 m (by omega) 0 * G m) := h1
              _ ≤ (136 / 100 : ℚ) ^ m * ((136 / 100 : ℚ) * gsSqS B0 (m + 1) (by omega) 0 * G (m + 1)) :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
              _ = (136 / 100 : ℚ) * (136 / 100 : ℚ) ^ m * (gsSqS B0 (m + 1) (by omega) 0 * G (m + 1)) := by ring
        exact hgo l hl
      have hal : (136 / 100 : ℚ) ^ l ≤ (6 / 5 : ℚ) ^ (2 * l) := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) l
      have hGl_sq : G l ≤ G_sqrt ^ 2 := (hchol.hG_le l (by omega)).trans P.hGsq_sq
      have hsq : (gsRS B0 i l hik (by omega) 0) ^ 2 ≤ (S1 * G_sqrt * (6 / 5 : ℚ) ^ l * gsSqS B0 l (by omega) 0) ^ 2 := by
        calc _ ≤ rowSqS B0 i hik 0 * gsSqS B0 l (by omega) 0 := gsRS_sq_le_rowSqS_mul_gsSqS B0 hik (by omega) 0
          _ ≤ S1 ^ 2 * gsSqS B0 l (by omega) 0 * 1 := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_right (hrowS i hihi hik) hgs_l.le
          _ ≤ S1 ^ 2 * gsSqS B0 l (by omega) 0 * ((136 / 100 : ℚ) ^ l * (gsSqS B0 l (by omega) 0 * G l)) :=
              mul_le_mul_of_nonneg_left hlow_l (by positivity)
          _ ≤ S1 ^ 2 * gsSqS B0 l (by omega) 0 * ((6 / 5 : ℚ) ^ (2 * l) * (gsSqS B0 l (by omega) 0 * G_sqrt ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hal (mul_le_mul_of_nonneg_left hGl_sq hgs_l.le)
                (mul_nonneg hgs_l.le (by linarith only [hchol.hG_ge1 l])) (by positivity)) (by positivity)
          _ = (S1 * G_sqrt * (6 / 5 : ℚ) ^ l * gsSqS B0 l (by omega) 0) ^ 2 := by rw [mul_comm 2 l, pow_mul]; ring
      have h := sq_le_sq.mp hsq
      have hrnn : 0 ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ l * gsSqS B0 l (by omega) 0 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [P.hS1_ge]) (by linarith only [P.hGsq_ge])) (by positivity)) hgs_l.le
      rwa [abs_of_nonneg hrnn] at h
    have hunred := fp_cholesky_unreduced_err_tight hchol hik (Nat.zero_le 384) P.hS1_ge P.hGsq_ge P.hGsq_sq
      (hrowS i hihi hik) (fpCholRShift G0 MU0 D0 i) (fpCholMUShift G0 MU0 D0 i)
      (fun j hj => by
        have h := fpCholRShift_matches_def' B0 G0 MU0 D0 (mode := 0) (sh2 := 0) hik (by decide)
          (by simpa only [Nat.add_zero] using hG0_gram) j (by omega)
        simpa only [hj, ↓reduceIte] using h)
      (fun _ _ => rfl)
    have hsm_unred : ∀ j (hj : j < i), G j * G_sqrt * (9 / 2 : ℚ) ^ j * S1 / (2 : ℚ) ^ 384 ≤ 1 / 6000 := by
      intro j hj
      rw [div_le_div_iff₀ hP_pos (by norm_num)]
      have hGj : G j ≤ G k := hchol.hG_le j (by omega)
      have hpow : (9 / 2 : ℚ) ^ j ≤ (9 / 2 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : G j * G_sqrt ≤ G k * G_sqrt := mul_le_mul_of_nonneg_right hGj (by linarith only [P.hGsq_ge])
      have h2 : G j * G_sqrt * (9 / 2 : ℚ) ^ j ≤ G k * G_sqrt * (9 / 2 : ℚ) ^ k :=
        mul_le_mul h1 hpow (by positivity) (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by linarith only [P.hGsq_ge]))
      have h3 := mul_le_mul_of_nonneg_right h2 (by linarith only [P.hS1_ge])
      linarith only [h3, P.hP_unred]
    have hM0_bnd : ∀ j (hj : j < i), |(fpCholMUShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ (2 : ℚ) ^ 255 := by
      intro j hj
      have herr := (hunred j hj).2
      have hmu_le : |gsMuQ B0 i j hik (by omega)| ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ j := by
        have hgs_j := gsSqS_pos B0 hchol.hdet (by omega : j < k) 0
        have hr := hgsRS_bd j hj
        rw [gsRS_eq_mu_mul_gsSqS B0 hchol.hdet hik (by omega) hj 0, abs_mul, abs_of_pos hgs_j] at hr
        exact le_of_mul_le_mul_right hr hgs_j
      have h65 : (6 / 5 : ℚ) ^ j ≤ (48 / 25 : ℚ) ^ k :=
        (pow_le_pow_left₀ (by norm_num) (by norm_num) j).trans (pow_le_pow_right₀ (by norm_num) (by omega))
      have h254 : S1 * G_sqrt * (6 / 5 : ℚ) ^ j ≤ (2 : ℚ) ^ 254 := by
        have hSG : 0 ≤ S1 * G_sqrt := mul_nonneg (by linarith only [P.hS1_ge]) (by linarith only [P.hGsq_ge])
        have hnn : 0 ≤ (48 / 25 : ℚ) ^ k * G_sqrt * S1 :=
          mul_nonneg (mul_nonneg (by positivity) (by linarith only [P.hGsq_ge])) (by linarith only [P.hS1_ge])
        calc _ ≤ S1 * G_sqrt * (48 / 25 : ℚ) ^ k := mul_le_mul_of_nonneg_left h65 hSG
          _ ≤ 3 * (48 / 25 : ℚ) ^ k * G_sqrt * S1 := by linarith only [hnn]
          _ ≤ (2 : ℚ) ^ 254 := P.hS1_sr
      have htri := abs_add_le ((fpCholMUShift G0 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B0 i j hik (by omega))
        (gsMuQ B0 i j hik (by omega))
      rw [sub_add_cancel] at htri
      have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ 254 := one_le_pow₀ (by norm_num)
      have h2 : (2 : ℚ) ^ 255 = (2 : ℚ) ^ 254 + (2 : ℚ) ^ 254 := by rw [pow_succ]; ring
      linarith only [htri, herr, hsm_unred j hj, hmu_le, h254, h1, h2]
    obtain ⟨hG0_fit, hT0_fit, hP0_fit, hM0_fit⟩ :=
      fpChol_all_fit_tight hchol hik P.hk65 (by decide : 0 ≤ 1) (Nat.zero_le 384) P.hS1_ge P.hS1_le
        (fun r hr => hrowS r (by omega) (by omega))
        (fun l hl => by rw [gsSqS_zero]; exact (hgs_le l (by omega)).trans hM_S1_le)
        G0 (by simpa only [Nat.add_zero] using hG0_gram)
        (fun j hj => (hunred j hj).1.trans (by
          have h1 := (hsm_unred j hj).trans (by norm_num : (1 / 6000 : ℚ) ≤ 1)
          have := mul_le_mul_of_nonneg_right h1 (gsSqS_pos B0 hchol.hdet (by omega : j < k) 0).le
          rwa [one_mul] at this))
        (fun j hj => (hunred j hj).2.trans (by linarith only [hsm_unred j hj]))
        hM0_bnd
    refine ⟨G0, MU0, D0, hG0_eq, fun _ _ _ _ => rfl, fun _ _ => rfl, hD0_pos,
      by simpa only [Nat.add_zero] using hG0_fit,
      by simpa only [Nat.add_zero] using (fun j hj l hl => by
        have h := hT0_fit j hj l hl; simp only [hj, ↓reduceIte] at h; exact h),
      by simpa only [Nat.add_zero] using hP0_fit, hM0_fit, ?_⟩
    -- After unreduced Cholesky (s_c0), size-reduction on row i
    intro s_c0 hme_c0 hmuRow_c0
    have hB_c0 : ∀ r (hr : r ≤ i), ∀ c (hc : c < k), getS s_c0 (bEntryAddr sb k r c) 4 = B0 ⟨r, by omega⟩ ⟨c, hc⟩ := fun r hr c hc => by
      have hmul : r * k + c < 65 * 65 := by have := Nat.mul_le_mul (show r ≤ 64 by omega) hk65; omega
      have h1 : getS s_c0 (bEntryAddr sb k r c) 4 = getS s (bEntryAddr sb k r c) 4 :=
        getS_congr fun w hw => hme_c0.rdW_eq (by unfold bEntryAddr OFF_PB0; omega) (by
          unfold CholMod bEntryAddr OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
      rw [h1]; dsimp only [B0, stateToMat]; simp only [show r < m by omega, ↓reduceIte]
    let Bmat : Nat → Nat → Int := fun r c => if hr : r < k then if hc : c < k then B0 ⟨r, hr⟩ ⟨c, hc⟩ else 0 else 0
    let psi0 : Nat → Nat := fun r => getU s (psiEntryAddr sb r) 4
    let sr0 : SRState := { row := fun c => Bmat i c, muRow := fun l => getS s_c0 (muRowAddr sb l) 14, psiI := psi0 i }
    have hsr0_inv : FPSizeRedInvTight B0 B0 MU0 sr0.muRow i i 384 hik S1 (G k) G_sqrt := by
      refine ⟨le_rfl, sameRowLat_refl B0, rfl, fun _ _ => rfl, fun t ht1 ht2 => by omega, ?_, ?_⟩
      · intro l hl
        have hgs_l := gsSqS_pos B0 hchol.hdet (by omega : l < k) 0
        have hr := hgsRS_bd l hl
        rw [gsRS_eq_mu_mul_gsSqS B0 hchol.hdet hik (by omega) hl 0, abs_mul, abs_of_pos hgs_l] at hr
        have hmu_le : |gsMuQ B0 i l hik (by omega)| ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ l := le_of_mul_le_mul_right hr hgs_l
        have hpow : (6 / 5 : ℚ) ^ l ≤ (6 / 5 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
        simp only [Nat.sub_self, pow_zero, one_mul]
        have hle2 := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by linarith only [P.hS1_ge]) (by linarith only [P.hGsq_ge]))
        exact add_le_add (hmu_le.trans hle2) le_rfl
      · intro l hl
        dsimp only [sr0]; rw [hmuRow_c0 l hl]
        simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, add_zero]
        have h1 := (hunred l hl).2
        have hGl : G l ≤ G k := hchol.hG_le l (by omega)
        exact h1.trans (mul_le_mul_of_nonneg_left
          ((div_le_div_iff_of_pos_right hP_pos).mpr (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGl (by linarith only [P.hGsq_ge])) (by positivity))
            (by linarith only [P.hS1_ge]))) (by norm_num))
    have hM_fit_i : (1 + (i : ℚ)) * M_sq ≤ ((2 : ℚ) ^ 156) ^ 2 := by
      have hi65 : (1 + (i : ℚ)) ≤ 65 := by exact_mod_cast (by omega : 1 + i ≤ 65)
      exact (mul_le_mul_of_nonneg_right hi65 P.hM_nn).trans P.hM_156
    have hS1_fit_i : 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1 ≤ (2 : ℚ) ^ 254 := by
      have hpow : (48 / 25 : ℚ) ^ i ≤ (48 / 25 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
      calc _ ≤ 3 * (48 / 25 : ℚ) ^ k * G_sqrt * S1 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num))
              (by linarith only [P.hGsq_ge])) (by linarith only [P.hS1_ge])
        _ ≤ (2 : ℚ) ^ 254 := P.hS1_sr
    obtain ⟨hsr_fit, B_sr, hlat_sr, hdet_sr, hphi_sr, hoth_sr, ⟨c_sr, hc_sr0, hc_sr⟩, hrow_sr, hred_sr, hgs_sr, hrowSq_sr, h254_sr, hfin255_sr, _⟩ :=
      srLoopFn_sound_tight (B_init := B_init) (trackPsi := 0) (p := 0) hchol him P.hm_k P.hk65 P.hS1_ge P.hGsq_ge P.hP_unred P.hM_nn hgs_le
        (fun a ha => hB254 a (by omega) (by omega)) hS1_fit_i (hB254 i hihi hik) hM_fit_i
        Bmat (fun r hr c hc => by dsimp only [Bmat]; simp only [show r < k by omega, hc, ↓reduceDIte])
        psi0 psi0 (fun h => (h rfl).elim) sr0
        (fun c hc => by dsimp only [sr0, Bmat]; simp only [hik, hc, ↓reduceDIte])
        (fun h => (h rfl).elim) hsr0_inv
    refine ⟨Bmat, psi0, 0, sr0,
      fun r hr c hc => by rw [hB_c0 r hr c hc]; dsimp only [Bmat]; simp only [Nat.lt_of_le_of_lt hr hik, hc, ↓reduceDIte],
      fun h => (h rfl).elim, fun _ _ => rfl, fun l _ => srState_muRow_mk' _ _ _ l, fun _ => rfl,
      fun _ => ⟨hsr_fit, hfin255_sr⟩, ?_⟩
    -- After sizeRed: post-reduction Cholesky (mode = 1)
    intro s_sr hs_i0 hs_i1
    have hB1_eq : stateToMat sb m B_init s_sr = B_sr := by
      funext r c
      by_cases hi0 : i = 0
      · subst hi0; rw [hs_i0 rfl]
        by_cases hr0 : r.val = 0
        · have := hrow_sr c.val c.isLt
          dsimp only [srLoopFn, sr0, Bmat] at this
          simp only [hik, c.isLt, ↓reduceDIte] at this
          rw [show r = ⟨0, hik⟩ from Fin.ext hr0]; exact this
        · exact hoth_sr r.val r.isLt hr0 ▸ rfl
      · obtain ⟨hme_sr, hrow_m, _⟩ := hs_i1 (by omega)
        by_cases hrm : r.val < m
        · dsimp only [stateToMat]; simp only [hrm, ↓reduceIte]
          by_cases hri : r.val = i
          · rw [show r = ⟨i, hik⟩ from Fin.ext hri]; dsimp only; rw [hrow_m c.val c.isLt, hrow_sr c.val c.isLt]
          · have hmul : r.val * k + c.val < 65 * 65 := by have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
            have h1 : getS s_sr (bEntryAddr sb k r.val c.val) 4 = getS s_c0 (bEntryAddr sb k r.val c.val) 4 :=
              getS_congr fun w hw => hme_sr.rdW_eq (by unfold bEntryAddr OFF_PB0; omega) (by
                unfold SizeRedMod bEntryAddr fpSlotAddr psiEntryAddr OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP OFF_PSI_ARR
                rintro (h|h|h|h|h|⟨_, h⟩) <;> try omega
                · by_cases hlt : r.val < i
                  · have hmul1 : (r.val + 1) * k ≤ i * k := Nat.mul_le_mul_right k (by omega)
                    rw [Nat.add_mul, Nat.one_mul] at hmul1; have hc := c.isLt; omega
                  · have hmul1 : (i + 1) * k ≤ r.val * k := Nat.mul_le_mul_right k (by omega)
                    rw [Nat.add_mul, Nat.one_mul] at hmul1; omega)
            have h2 : getS s_c0 (bEntryAddr sb k r.val c.val) 4 = getS s (bEntryAddr sb k r.val c.val) 4 :=
              getS_congr fun w hw => hme_c0.rdW_eq (by unfold bEntryAddr OFF_PB0; omega) (by
                unfold CholMod bEntryAddr OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
            rw [h1, h2, congrFun (hoth_sr r.val r.isLt hri) c]
            dsimp only [B0, stateToMat]; simp only [hrm, ↓reduceIte]
        · dsimp only [stateToMat]; simp only [hrm, ↓reduceIte]
          rw [congrFun (hoth_sr r.val r.isLt (by omega)) c]
          dsimp only [B0, stateToMat]; simp only [hrm, ↓reduceIte]
    have hchol_sr : FPCholeskyInvTight B_sr MU0 D0 i 384 0 (136 / 100) G := by
      have hdet_sr' : (Matrix.of B_sr).det ≠ 0 := by rw [hdet_sr]; exact hchol.hdet
      have hb_sr : ∀ t (ht : t < i), bStar B_sr t (by omega) = bStar B0 t (by omega) := by
        intro t; induction t using Nat.strong_induction_on with
        | ind t iht =>
          intro ht; funext c
          conv_lhs => rw [bStar]
          conv_rhs => rw [bStar]
          dsimp only; rw [congrFun (hoth_sr t (by omega) (by omega)) c]; congr 1
          refine Finset.sum_congr rfl fun u _ => ?_
          have hu := iht u.val u.isLt (by omega)
          have hrt : (fun r => (B_sr ⟨t, by omega⟩ r : ℚ)) = fun r => (B0 ⟨t, by omega⟩ r : ℚ) := by
            funext r; rw [congrFun (hoth_sr t (by omega) (by omega)) r]
          simp only [hu, hrt]
      have hmu_sr_eq : ∀ a b (ha : a < i) (hb : b < a),
          gsMuQ B_sr a b (by omega) (by omega) = gsMuQ B0 a b (by omega) (by omega) := fun a b ha hb => by
        unfold gsMuQ; rw [hb_sr b (by omega)]
        have hra : (fun r => (B_sr ⟨a, by omega⟩ r : ℚ)) = fun r => (B0 ⟨a, by omega⟩ r : ℚ) := by
          funext r; rw [congrFun (hoth_sr a (by omega) (by omega)) r]
        rw [hra]
      have hsq_sr_eq : ∀ a (ha : a < k), gsSqS B_sr a ha 0 = gsSqS B0 a ha 0 := fun a ha => by
        unfold gsSqS; rw [hgs_sr a ha]
      exact ⟨hchol.hi, hdet_sr', hchol.halpha_ge, hchol.halpha_le, hchol.hG_ge1, hchol.hG_le, hchol.hG_big,
        fun hi0 => by rw [hsq_sr_eq 0 (by omega)]; exact hchol.hlow0 hi0,
        fun hi0 => by rw [hsq_sr_eq 0 (by omega)]; exact hchol.hD0_exact hi0,
        fun a b ha hb => by rw [hmu_sr_eq a b ha hb]; exact hchol.hmu a b ha hb,
        fun a ha => by rw [hsq_sr_eq a (by omega), hsq_sr_eq (a + 1) (by omega)]; exact hchol.hlov a ha,
        fun a ha => by rw [hsq_sr_eq a (by omega)]; exact hchol.hD_err a ha,
        fun a b ha hb => by rw [hmu_sr_eq a b ha hb]; exact hchol.hMU_err a b ha hb,
        fun a ha ha0 => by rw [hmu_sr_eq a 0 ha ha0]; exact hchol.hMU0_err a ha ha0⟩
    have hrowS_sr : ∀ r (hr : r ≤ i), rowSqS B_sr r (by omega) 0 ≤ S1 ^ 2 := by
      intro r hr
      by_cases hri : r = i
      · subst hri; unfold rowSqS; rw [pow_zero, div_one]
        have h65 : (1 + (r : ℚ)) * M_sq ≤ 65 * M_sq := by
          have hle : (r : ℚ) + 1 ≤ 65 := by exact_mod_cast (by omega : r + 1 ≤ 65)
          exact mul_le_mul_of_nonneg_right (by linarith only [hle]) P.hM_nn
        exact (hrowSq_sr.trans h65).trans P.hM_S1
      · have hrow_eq : rowSqQ B_sr r (by omega) = rowSqQ B0 r (by omega) := by
          rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
          exact Finset.sum_congr rfl fun c _ => by rw [congrFun (hoth_sr r (by omega) hri) c]
        unfold rowSqS; rw [hrow_eq]; exact hrowS r (by omega) (by omega)
    set G1 : Nat → Nat → Int := fun a b =>
      if ha : a < k then if hb : b < k then gramMat B_sr ⟨a, ha⟩ ⟨b, hb⟩ * (2 : Int) ^ 384 else 0 else 0
    have hG1_eq : ∀ j < i + 1, G1 i j = rowGram4 s_sr (bEntryAddr sb k i 0) (bEntryAddr sb k j 0) k * (2 : Int) ^ 384 := by
      intro j hj; dsimp only [G1]; simp only [hik, show j < k by omega, ↓reduceDIte]
      rw [stateToMat_gram_eq him (by omega) P.hm_k, hB1_eq]
    have hG1_gram : ∀ j (hj : j < i + 1), G1 i j = gramMat B_sr ⟨i, hik⟩ ⟨j, by omega⟩ * (2 : Int) ^ (384 - 0) := by
      intro j hj; dsimp only [G1]; simp only [hik, show j < k by omega, ↓reduceDIte, Nat.sub_zero]
    have hred1 := fp_cholesky_reduced_err_tight hchol_sr hik (Nat.zero_le 384) hred_sr
      (fpCholRShift G1 MU0 D0 i) (fpCholMUShift G1 MU0 D0 i)
      (fun j hj => fpCholRShift_matches_def' B_sr G1 MU0 D0 (mode := 1) (sh2 := 0) hik le_rfl hG1_gram j (by omega))
      (fun _ _ => rfl)
    have hsm_red : ∀ j (hj : j < i), (27 / 20 : ℚ) * (G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ 384) ≤ 1 / 1000 := by
      intro j hj
      rw [mul_div_assoc', div_le_iff₀ hP_pos]
      have hmul : G j * (37 / 10 : ℚ) ^ j ≤ G k * (37 / 10 : ℚ) ^ k :=
        mul_le_mul (hchol_sr.hG_le j (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by linarith only [hchol_sr.hG_ge1 k])
      have hnn : 0 ≤ G k * (37 / 10 : ℚ) ^ k := mul_nonneg (by linarith only [hchol_sr.hG_ge1 k]) (by positivity)
      calc (27 / 20 : ℚ) * (G j * (37 / 10 : ℚ) ^ j)
          ≤ (27 / 20 : ℚ) * (G k * (37 / 10 : ℚ) ^ k) := mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ ≤ (1 / 1000 : ℚ) * (G k * (37 / 10 : ℚ) ^ k * 10000) := by linarith only [hnn]
        _ ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ 384 := mul_le_mul_of_nonneg_left hchol_sr.hG_big (by norm_num)
    have hM1_one : ∀ j (hj : j < i), |(fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384| ≤ 1 := by
      intro j hj
      have herr := (hred1.1 j hj).2
      have htri := abs_add_le ((fpCholMUShift G1 MU0 D0 i j : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B_sr i j hik (by omega))
        (gsMuQ B_sr i j hik (by omega))
      rw [sub_add_cancel] at htri
      linarith only [htri, herr, hsm_red j hj, hred_sr j hj]
    obtain ⟨hG1_fit, hT1_fit, hP1_fit, hM1_fit⟩ :=
      fpChol_all_fit_tight hchol_sr hik P.hk65 le_rfl (Nat.zero_le 384) P.hS1_ge P.hS1_le
        hrowS_sr (fun l hl => by rw [gsSqS_zero, hgs_sr l (by omega)]; exact (hgs_le l (by omega)).trans hM_S1_le)
        G1 hG1_gram
        (fun j hj => (hred1.1 j hj).1.trans (by
          have h1 : (73 / 100 : ℚ) * (G j * (37 / 10 : ℚ) ^ j / (2 : ℚ) ^ 384) ≤ 1 := by linarith only [hsm_red j hj]
          have := mul_le_mul_of_nonneg_right h1 (gsSqS_pos B_sr hchol_sr.hdet (by omega : j < k) 0).le
          rwa [one_mul] at this))
        (fun j hj => (hred1.1 j hj).2.trans (by linarith only [hsm_red j hj]))
        (fun j hj => (hM1_one j hj).trans (one_le_pow₀ (by norm_num)))
    refine ⟨G1, hG1_eq, hG1_fit, hT1_fit, hP1_fit, hM1_fit, ?_⟩
    -- After post-reduction Cholesky (s_c1): Lovász test + Swap/Pass!
    intro s_c1 hme_c1 hR_c1 hM_c1
    have hB_c1 : stateToMat sb m B_init s_c1 = B_sr := by
      rw [← hB1_eq]; funext r c
      dsimp only [stateToMat]; split_ifs with hrm
      · have hmul : r.val * k + c.val < 65 * 65 := by have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
        exact getS_congr fun w hw => hme_c1.rdW_eq (by unfold bEntryAddr OFF_PB0; omega) (by
          unfold CholMod bEntryAddr OFF_PB0 OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
      · rfl
    have hM1_447 : ∀ j < i, -(2 ^ 447 : Int) ≤ fpCholMUShift G1 MU0 D0 i j ∧ fpCholMUShift G1 MU0 D0 i j < 2 ^ 447 := by
      intro j hj
      have h1 := hM1_one j hj
      rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at h1
      have h2 := rat_pow2_to_int_abs h1
      have h384 := int_pow2_lt (a := 384) (b := 447) (by decide)
      exact ⟨(neg_lt_neg h384).le.trans h2.1, lt_of_le_of_lt h2.2 h384⟩
    have hlov_fit : lo < i →
        let m_v := fpCholMUShift G1 MU0 D0 i (i - 1);
        let d_v := D0 (i - 1);
        let r_v := fpCholRShift G1 MU0 D0 i i;
        (-(2 ^ 895 : Int) ≤ (m_v * m_v) / (2 : Int) ^ 384 ∧ (m_v * m_v) / (2 : Int) ^ 384 < 2 ^ 895) ∧
        (-(2 ^ 895 : Int) ≤ (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 ∧
          (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 < 2 ^ 895) ∧
        (-(2 ^ 895 : Int) ≤ r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 ∧
          r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 < 2 ^ 895) ∧
        (-(2 ^ 895 : Int) ≤ 100 * (r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384) ∧
          100 * (r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384) < 2 ^ 895) ∧
        (-(2 ^ 895 : Int) ≤ 99 * d_v ∧ 99 * d_v < 2 ^ 895) := by
      intro hlo_i m_v d_v r_v
      have hi1 : 1 ≤ i := by omega
      have hm1 := hM1_one (i - 1) (by omega)
      rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at hm1
      have hm_i := rat_pow2_to_int_abs hm1
      have hd_gs : gsSqS B_sr (i - 1) (by omega) 0 ≤ (2 : ℚ) ^ 302 := by
        rw [gsSqS_zero, hgs_sr (i - 1) (by omega)]; exact (hgs_le (i - 1) (by omega)).trans P.hM_le
      have hG_sm_i : G (i - 1) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384 ≤ 1 := by
        rw [div_le_one hP_pos]
        have hmul : G (i - 1) * (37 / 10 : ℚ) ^ i ≤ G k * (37 / 10 : ℚ) ^ k :=
          mul_le_mul (hchol_sr.hG_le (i - 1) (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by linarith only [hchol_sr.hG_ge1 k])
        have hnn : 0 ≤ G k * (37 / 10 : ℚ) ^ k := mul_nonneg (by linarith only [hchol_sr.hG_ge1 k]) (by positivity)
        have hbig : G k * (37 / 10 : ℚ) ^ k * 10000 ≤ (2 : ℚ) ^ 384 := hchol_sr.hG_big
        have hstep : G k * (37 / 10 : ℚ) ^ k ≤ G k * (37 / 10 : ℚ) ^ k * 10000 :=
          le_mul_of_one_le_right hnn (by norm_num)
        exact hmul.trans (hstep.trans hbig)
      have hd_q : |(d_v : ℚ) / (2 : ℚ) ^ 384| ≤ 2 * (2 : ℚ) ^ 302 := by
        have herr := hchol_sr.hD_err (i - 1) (by omega)
        have hsm : G (i - 1) * (37 / 10 : ℚ) ^ (i - 1) / (2 : ℚ) ^ 384 ≤ 1 := by
          have hpow : (37 / 10 : ℚ) ^ (i - 1) ≤ (37 / 10 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
          have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by linarith only [hchol_sr.hG_ge1 (i - 1)])) hP_pos.le
          exact h1.trans hG_sm_i
        have htri := abs_add_le ((d_v : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_sr (i - 1) (by omega) 0) (gsSqS B_sr (i - 1) (by omega) 0)
        rw [sub_add_cancel, abs_of_pos (gsSqS_pos B_sr hchol_sr.hdet (by omega) 0)] at htri
        have hmul2 := mul_le_mul hsm hd_gs (gsSqS_pos B_sr hchol_sr.hdet (by omega) 0).le (by norm_num)
        linarith only [htri, herr, hmul2, hd_gs]
      have hd_i : -(2 ^ 687 : Int) ≤ d_v ∧ d_v ≤ 2 ^ 687 := by
        rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at hd_q
        have hpow : 2 * (2 : ℚ) ^ 302 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 687 := by rw [mul_comm 2, ← pow_succ, ← pow_add]
        exact rat_pow2_to_int_abs (hpow ▸ hd_q)
      have hr_q : |(r_v : ℚ) / (2 : ℚ) ^ 384| ≤ 2 * (2 : ℚ) ^ 302 := by
        have herr := hred1.2.2 hi1
        have hgs_i : gsSqS B_sr i hik 0 ≤ (2 : ℚ) ^ 302 := by
          rw [gsSqS_zero, hgs_sr i hik]; exact (hgs_le i hik).trans P.hM_le
        have htri := abs_add_le ((r_v : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_sr i hik 0) (gsSqS B_sr i hik 0)
        rw [sub_add_cancel, abs_of_pos (gsSqS_pos B_sr hchol_sr.hdet hik 0)] at htri
        have hmul2 := mul_le_mul (by linarith only [hG_sm_i] : (73 / 100 : ℚ) * (G (i - 1) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) ≤ 1)
          hd_gs (gsSqS_pos B_sr hchol_sr.hdet (by omega) 0).le (by norm_num)
        linarith only [htri, herr, hmul2, hgs_i]
      have hr_i : -(2 ^ 687 : Int) ≤ r_v ∧ r_v ≤ 2 ^ 687 := by
        rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at hr_q
        have hpow : 2 * (2 : ℚ) ^ 302 * (2 : ℚ) ^ 384 = (2 : ℚ) ^ 687 := by rw [mul_comm 2, ← pow_succ, ← pow_add]
        exact rat_pow2_to_int_abs (hpow ▸ hr_q)
      have ht1_i : -(2 ^ 384 : Int) ≤ (m_v * m_v) / (2 : Int) ^ 384 ∧ (m_v * m_v) / (2 : Int) ^ 384 ≤ 2 ^ 384 := by
        have hpos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
        have hsq_le : m_v * m_v ≤ (2 : Int) ^ 384 * (2 : Int) ^ 384 := by
          rw [← abs_mul_abs_self]; exact mul_le_mul (abs_le.mpr hm_i) (abs_le.mpr hm_i) (abs_nonneg _) hpos.le
        exact ⟨le_trans (neg_nonpos.mpr hpos.le) (Int.ediv_nonneg (mul_self_nonneg m_v) hpos.le),
          Int.ediv_le_of_le_mul hpos hsq_le⟩
      have hmu2d_i : -(2 ^ 687 : Int) ≤ (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 ∧
          (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 ≤ 2 ^ 687 := by
        have hpos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
        have hdp : 0 < d_v := hD0_pos (i - 1) (by omega)
        have ht1_nn : 0 ≤ (m_v * m_v) / (2 : Int) ^ 384 := Int.ediv_nonneg (mul_self_nonneg _) hpos.le
        have hprod_le : ((m_v * m_v) / (2 : Int) ^ 384) * d_v ≤ (2 : Int) ^ 687 * (2 : Int) ^ 384 := by
          rw [mul_comm ((2 : Int) ^ 687)]; exact mul_le_mul ht1_i.2 hd_i.2 hdp.le hpos.le
        exact ⟨le_trans (neg_nonpos.mpr (pow_nonneg (by decide) 687)) (Int.ediv_nonneg (mul_nonneg ht1_nn hdp.le) hpos.le),
          Int.ediv_le_of_le_mul hpos hprod_le⟩
      have h384_lt := int_pow2_lt (a := 384) (b := 895) (by decide)
      have h687_lt := int_mul_pow2_lt (c := 200) (a := 687) (b := 895) (by decide) (by decide)
      have h687_nn : (0 : Int) ≤ (2 : Int) ^ 687 := pow_nonneg (by decide) 687
      have h1_687 : (2 : Int) ^ 687 < 2 ^ 895 := lt_of_le_of_lt (le_mul_of_one_le_left h687_nn (by decide)) h687_lt
      have h2_687 : (2 : Int) * (2 : Int) ^ 687 < 2 ^ 895 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by decide : (2 : Int) ≤ 200) h687_nn) h687_lt
      have h99_687 : (99 : Int) * (2 : Int) ^ 687 < 2 ^ 895 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by decide : (99 : Int) ≤ 200) h687_nn) h687_lt
      have hsum_lo : -(2 * (2 : Int) ^ 687) ≤ r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 := by
        rw [two_mul, neg_add]; exact add_le_add hr_i.1 hmu2d_i.1
      have hsum_hi : r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384 ≤ 2 * (2 : Int) ^ 687 := by
        rw [two_mul]; exact add_le_add hr_i.2 hmu2d_i.2
      have h100_lo : -(200 * (2 : Int) ^ 687) ≤ 100 * (r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384) := by
        have h := mul_le_mul_of_nonneg_left hsum_lo (by decide : (0 : Int) ≤ 100); rwa [mul_neg, ← mul_assoc] at h
      have h100_hi : 100 * (r_v + (((m_v * m_v) / (2 : Int) ^ 384) * d_v) / (2 : Int) ^ 384) ≤ 200 * (2 : Int) ^ 687 := by
        have h := mul_le_mul_of_nonneg_left hsum_hi (by decide : (0 : Int) ≤ 100); rwa [← mul_assoc] at h
      have h99_lo : -(99 * (2 : Int) ^ 687) ≤ 99 * d_v := by
        have h := mul_le_mul_of_nonneg_left hd_i.1 (by decide : (0 : Int) ≤ 99); rwa [mul_neg] at h
      have h99_hi : 99 * d_v ≤ 99 * (2 : Int) ^ 687 := mul_le_mul_of_nonneg_left hd_i.2 (by decide : (0 : Int) ≤ 99)
      exact ⟨⟨(neg_lt_neg h384_lt).le.trans ht1_i.1, lt_of_le_of_lt ht1_i.2 h384_lt⟩,
        ⟨(neg_lt_neg h1_687).le.trans hmu2d_i.1, lt_of_le_of_lt hmu2d_i.2 h1_687⟩,
        ⟨(neg_lt_neg h2_687).le.trans hsum_lo, lt_of_le_of_lt hsum_hi h2_687⟩,
        ⟨(neg_lt_neg h687_lt).le.trans h100_lo, lt_of_le_of_lt h100_hi h687_lt⟩,
        ⟨(neg_lt_neg h99_687).le.trans h99_lo, lt_of_le_of_lt h99_hi h99_687⟩⟩
    have hspan_sr : ∀ r (hr : r < k), lo ≤ r → r < hi →
        ∃ c : Fin k → Int, (∀ j : Fin k, hi ≤ j.val → c j = 0) ∧
          ∀ t : Fin k, B_sr ⟨r, hr⟩ t = ∑ j : Fin k, c j * B_init j t := by
      intro r hr hlor hrhi
      by_cases hri : r = i
      · subst hri
        choose C hC0 hC using fun (j : Fin k) (hj : j.val < hi) =>
          if h1 : lo ≤ j.val then hspan_blk j.val j.isLt h1 hj
          else ⟨fun u => if u = j then 1 else 0,
            fun u hu => ite_eq_right (fun h => by have := congrArg Fin.val h; omega),
            fun t => by
              rw [Finset.sum_eq_single j]
              · simp only [↓reduceIte, one_mul, hfix j.val j.isLt (Or.inl (by omega))]
              · intro u _ hne; simp only [hne, ↓reduceIte, zero_mul]
              · intro h; exact (h (Finset.mem_univ _)).elim⟩
        refine ⟨fun u => ∑ j : Fin k, if hj : j.val < hi then c_sr j * C j hj u else 0,
          fun u hu => Finset.sum_eq_zero fun j _ => by
            by_cases hj : j.val < hi
            · simp only [hj, ↓reduceDIte, hC0 j hj u hu, mul_zero]
            · simp only [hj, ↓reduceDIte],
          fun t => by
            rw [hc_sr t]
            calc ∑ j : Fin k, c_sr j * B0 j t
                = ∑ j : Fin k, if hj : j.val < hi then c_sr j * ∑ u : Fin k, C j hj u * B_init u t else 0 :=
                  Finset.sum_congr rfl fun j _ => by
                    by_cases hj : j.val < hi
                    · simp only [hj, ↓reduceDIte, hC j hj t]
                    · simp only [hj, ↓reduceDIte, hc_sr0 j (by omega), zero_mul]
              _ = ∑ j : Fin k, ∑ u : Fin k, (if hj : j.val < hi then c_sr j * C j hj u else 0) * B_init u t :=
                  Finset.sum_congr rfl fun j _ => by
                    split_ifs with hj
                    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
                    · exact (Finset.sum_eq_zero fun u _ => zero_mul _).symm
              _ = ∑ u : Fin k, (∑ j : Fin k, if hj : j.val < hi then c_sr j * C j hj u else 0) * B_init u t := by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => (Finset.sum_mul ..).symm⟩
      · rw [hoth_sr r hr hri]; exact hspan_blk r hr hlor hrhi
    have hbD_sr_eq : ∀ t ≤ hi, bD (gramMat B_sr) t = bD (gramMat B0) t := fun t ht => by
      have h1 := bD_eq_prod_gsSqQ B_sr (by rw [hdet_sr]; exact hchol.hdet) (by omega : t ≤ k)
      have h2 := bD_eq_prod_gsSqQ B0 hchol.hdet (by omega : t ≤ k)
      have hprod : ∏ r : Fin t, gsSqQ B_sr r.val (by omega) = ∏ r : Fin t, gsSqQ B0 r.val (by omega) :=
        Finset.prod_congr rfl fun r _ => hgs_sr r.val (by omega)
      exact_mod_cast h1.trans (hprod.trans h2.symm)
    refine ⟨hlov_fit, hM1_447, fun _ h => (h rfl).elim, ?_, ?_⟩
    · -- Swap branch (lo < i ∧ swapCond)
      intro s_sw hlo_i hswap hme_sw hBsw _
      have hi1 : 1 ≤ i := by omega
      have hlov := fp_lovasz_sound_tight hchol_sr hi1 hik
        (by rw [P.hG_const i (by omega), P.hG_const (i - 1) (by omega)])
        (hred_sr (i - 1) (by omega)) (hred1.2.2 hi1) (hred1.1 (i - 1) (by omega)).2
      have hfail := hlov.1 hswap
      clear hlov_fit hM1_447 hG1_fit hT1_fit hP1_fit hM1_fit hswap hlov hG0_fit hT0_fit hsr_fit hM1_one hred1
      have hsw_math := fp_swap_decreases_phi_and_preserves_max B_sr hchol_sr.hdet hi1 hik (by decide) (by decide) hfail
      have hB_sw_eq : stateToMat sb m B_init s_sw = rowSwap B_sr ⟨i - 1, by omega⟩ ⟨i, hik⟩ := by
        funext r c
        by_cases hrm : r.val < m
        · dsimp only [stateToMat]; simp only [hrm, ↓reduceIte]
          by_cases h1 : r.val = i - 1
          · rw [show r = ⟨i - 1, by omega⟩ from Fin.ext h1, (hBsw c.val c.isLt).1]
            dsimp only [rowSwap]; rw [Equiv.swap_apply_left]
            have := congrFun (congrFun hB_c1 ⟨i, hik⟩) c
            dsimp only [stateToMat] at this; simp only [him, ↓reduceIte] at this; exact this
          · by_cases h2 : r.val = i
            · rw [show r = ⟨i, hik⟩ from Fin.ext h2, (hBsw c.val c.isLt).2]
              dsimp only [rowSwap]; rw [Equiv.swap_apply_right]
              have := congrFun (congrFun hB_c1 ⟨i - 1, by omega⟩) c
              dsimp only [stateToMat] at this; simp only [show i - 1 < m by omega, ↓reduceIte] at this; exact this
            · have hne1 : r ≠ ⟨i - 1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
              have hne2 : r ≠ ⟨i, hik⟩ := fun h => h2 (congrArg Fin.val h)
              dsimp only [rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
              have hmul : r.val * k + c.val < 65 * 65 := by have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
              have heq_c1 : getS s_sw (bEntryAddr sb k r.val c.val) 4 = getS s_c1 (bEntryAddr sb k r.val c.val) 4 :=
                getS_congr fun w hw => hme_sw _ (by unfold bEntryAddr OFF_PB0; omega) (by
                  unfold LovTestMod SwapRowsMod bEntryAddr fpSlotAddr psiEntryAddr OFF_PB0 OFF_FP_TB OFF_DIVTMP OFF_PSI_ARR
                  rintro ((h|h)|(h|h|⟨_, h|h⟩)) <;> try omega
                  · by_cases hlt : r.val < i - 1
                    · have hmul1 : (r.val + 1) * k ≤ (i - 1) * k := Nat.mul_le_mul_right k (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at hmul1; have hc := c.isLt; omega
                    · have hmul1 : (i - 1 + 1) * k ≤ r.val * k := Nat.mul_le_mul_right k (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at hmul1; omega
                  · by_cases hlt : r.val < i
                    · have hmul1 : (r.val + 1) * k ≤ i * k := Nat.mul_le_mul_right k (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at hmul1; have hc := c.isLt; omega
                    · have hmul1 : (i + 1) * k ≤ r.val * k := Nat.mul_le_mul_right k (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at hmul1; omega)
              rw [heq_c1]
              have := congrFun (congrFun hB_c1 r) c
              dsimp only [stateToMat] at this; simp only [hrm, ↓reduceIte] at this; exact this
        · dsimp only [stateToMat]; simp only [hrm, ↓reduceIte]
          have hne1 : r ≠ ⟨i - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : r ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          dsimp only [rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          rw [congrFun (hoth_sr r.val r.isLt (by omega)) c]
          dsimp only [B0, stateToMat]; simp only [hrm, ↓reduceIte]
      have hne_sw : (⟨i - 1, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      set B_sw := rowSwap B_sr ⟨i - 1, by omega⟩ ⟨i, hik⟩
      have hdet_sw_abs : |(Matrix.of B_sw).det| = |(Matrix.of B_init).det| := by
        rw [det_rowSwap B_sr hne_sw, abs_neg, hdet_sr, hdet_eq]
      have hdet_sw_nz : (Matrix.of B_sw).det ≠ 0 := by
        rw [det_rowSwap B_sr hne_sw]; exact neg_ne_zero.mpr hchol_sr.hdet
      have hsw_sym : SameRowLat B_sw B_sr :=
        ⟨(sameRowLat_rowSwap B_sr ⟨i - 1, by omega⟩ ⟨i, hik⟩).2,
         (sameRowLat_rowSwap B_sr ⟨i - 1, by omega⟩ ⟨i, hik⟩).1⟩
      have hlat_sw : SameRowLat B_sw B_init := sameRowLat_trans hsw_sym (sameRowLat_trans hlat_sr hlat)
      have hfix_sw : ∀ r (hr : r < k), (r < lo ∨ hi ≤ r) → B_sw ⟨r, hr⟩ = B_init ⟨r, hr⟩ := fun r hr hdisj => by
        have hne1 : (⟨r, hr⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : (⟨r, hr⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        funext c; dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        rw [congrFun (hoth_sr r hr (by omega)) c]; exact congrFun (hfix r hr hdisj) c
      have hgs_sw : ∀ l (hl : l < k), gsSqQ B_sw l hl ≤ M_sq := fun l hl => by
        have h1 := hsw_math.2 l hl
        have h2 := hgs_le (i - 1) (by omega); have h3 := hgs_le l hl
        rw [← hgs_sr (i - 1) (by omega)] at h2; rw [← hgs_sr l hl] at h3
        exact h1.trans (max_le h2 h3)
      have hrowS_sw : ∀ r (hr : r < hi) (hrk : r < k), rowSqS B_sw r hrk 0 ≤ S1 ^ 2 := fun r hr hrk => by
        by_cases h1 : r = i - 1
        · subst h1
          have hreq : rowSqQ B_sw (i - 1) hrk = rowSqQ B_sr i hik := by
            rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
            exact Finset.sum_congr rfl fun c _ => by dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_left]
          unfold rowSqS; rw [hreq]; exact hrowS_sr i le_rfl
        · by_cases h2 : r = i
          · subst h2
            have hreq : rowSqQ B_sw r hrk = rowSqQ B_sr (r - 1) (by omega) := by
              rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
              exact Finset.sum_congr rfl fun c _ => by dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_right]
            unfold rowSqS; rw [hreq]; exact hrowS_sr (r - 1) (by omega)
          · have hreq : rowSqQ B_sw r hrk = rowSqQ B0 r hrk := by
              rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
              exact Finset.sum_congr rfl fun c _ => by
                have hne1 : (⟨r, hrk⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
                have hne2 : (⟨r, hrk⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => h2 (congrArg Fin.val h)
                dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
                rw [congrFun (hoth_sr r hrk h2) c]
            unfold rowSqS; rw [hreq]; exact hrowS r hr hrk
      have hB254_sw : ∀ r (hr : r < hi) (hrk : r < k), ∀ c : Fin k, |(B_sw ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156 := fun r hr hrk c => by
        by_cases h1 : r = i - 1
        · subst h1; dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_left]; exact h254_sr c
        · by_cases h2 : r = i
          · subst h2; dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_right]
            rw [congrFun (hoth_sr (r - 1) (by omega) (by omega)) c]; exact hB254 (r - 1) (by omega) (by omega) c
          · have hne1 : (⟨r, hrk⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => h1 (congrArg Fin.val h)
            have hne2 : (⟨r, hrk⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => h2 (congrArg Fin.val h)
            dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            rw [congrFun (hoth_sr r hrk h2) c]; exact hB254 r hr hrk c
      have hMU_sw_eq : ∀ a < i - 1, ∀ b < a, getS s_sw (muTriAddr sb a b) 7 = MU0 a b := fun a ha b hb => by
        have htri_lt : a * (a - 1) / 2 + b < 2080 := by have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
        have hi_k : i * k + k ≤ 65 * 65 := by have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at h; exact h
        have hi1_k : (i - 1) * k + k ≤ 65 * 65 := by have h := Nat.mul_le_mul (show (i - 1) + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at h; exact h
        have h1 : getS s_sw (muTriAddr sb a b) 7 = getS s_c1 (muTriAddr sb a b) 7 :=
          getS_congr fun w hw => hme_sw _ (by unfold muTriAddr OFF_MU; omega) (by
            unfold LovTestMod SwapRowsMod muTriAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_MU OFF_PB0 OFF_FP_TB OFF_DIVTMP OFF_PSI_ARR
            rintro ((h|h)|(h|h|⟨_, h|h⟩)) <;> omega)
        have h2 : getS s_c1 (muTriAddr sb a b) 7 = getS s_sr (muTriAddr sb a b) 7 :=
          getS_congr fun w hw => hme_c1.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
            unfold CholMod muTriAddr OFF_MU OFF_R_ROW OFF_DIVTMP; omega)
        have ⟨hme_sr, _, _⟩ := hs_i1 hi1
        have h3 : getS s_sr (muTriAddr sb a b) 7 = getS s_c0 (muTriAddr sb a b) 7 :=
          getS_congr fun w hw => hme_sr.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
            unfold SizeRedMod muTriAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_MU OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP OFF_PSI_ARR
            rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
        have h4 : getS s_c0 (muTriAddr sb a b) 7 = getS s (muTriAddr sb a b) 7 :=
          getS_congr fun w hw => hme_c0.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
            unfold CholMod muTriAddr OFF_MU OFF_R_ROW OFF_DIVTMP; omega)
        exact h1.trans (h2.trans (h3.trans h4))
      have hD_sw_eq : ∀ a < i - 1, getS s_sw (dEntryAddr sb a) 14 = D0 a := fun a ha => by
        have hi_k : i * k + k ≤ 65 * 65 := by have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at h; exact h
        have hi1_k : (i - 1) * k + k ≤ 65 * 65 := by have h := Nat.mul_le_mul (show (i - 1) + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at h; exact h
        have h1 : getS s_sw (dEntryAddr sb a) 14 = getS s_c1 (dEntryAddr sb a) 14 :=
          getS_congr fun w hw => hme_sw _ (by unfold dEntryAddr OFF_D; omega) (by
            unfold LovTestMod SwapRowsMod dEntryAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_D OFF_PB0 OFF_FP_TB OFF_DIVTMP OFF_PSI_ARR
            rintro ((h|h)|(h|h|⟨_, h|h⟩)) <;> omega)
        have h2 : getS s_c1 (dEntryAddr sb a) 14 = getS s_sr (dEntryAddr sb a) 14 :=
          getS_congr fun w hw => hme_c1.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
            unfold CholMod dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
        have ⟨hme_sr, _, _⟩ := hs_i1 hi1
        have h3 : getS s_sr (dEntryAddr sb a) 14 = getS s_c0 (dEntryAddr sb a) 14 :=
          getS_congr fun w hw => hme_sr.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
            unfold SizeRedMod dEntryAddr bEntryAddr fpSlotAddr psiEntryAddr OFF_D OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP OFF_PSI_ARR
            rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
        have h4 : getS s_c0 (dEntryAddr sb a) 14 = getS s (dEntryAddr sb a) 14 :=
          getS_congr fun w hw => hme_c0.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
            unfold CholMod dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
        exact h1.trans (h2.trans (h3.trans h4))
      have hb_sw_lt : ∀ t (ht : t < i - 1), bStar B_sw t (by omega) = bStar B_sr t (by omega) := by
        intro t; induction t using Nat.strong_induction_on with
        | ind t iht =>
          intro ht; funext c
          conv_lhs => rw [bStar]
          conv_rhs => rw [bStar]
          dsimp only
          have hne1 : (⟨t, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : (⟨t, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hrt : (fun r => (B_sw ⟨t, by omega⟩ r : ℚ)) = fun r => (B_sr ⟨t, by omega⟩ r : ℚ) := by
            funext r; dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          rw [show (B_sw ⟨t, by omega⟩ c : ℚ) = (B_sr ⟨t, by omega⟩ c : ℚ) from congrFun hrt c, hrt]
          congr 1; exact Finset.sum_congr rfl fun u _ => by rw [iht u.val u.isLt (by omega)]
      have hsq_sw_lt : ∀ a (ha : a < i - 1), gsSqS B_sw a (by omega) 0 = gsSqS B_sr a (by omega) 0 := fun a ha => by
        unfold gsSqS gsSqQ; rw [hb_sw_lt a ha]
      have hmu_sw_lt : ∀ a b (ha : a < i - 1) (hb : b < a),
          gsMuQ B_sw a b (by omega) (by omega) = gsMuQ B_sr a b (by omega) (by omega) := fun a b ha hb => by
        unfold gsMuQ; rw [hb_sw_lt b (by omega)]
        have hne1 : (⟨a, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : (⟨a, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        have hra : (fun r => (B_sw ⟨a, by omega⟩ r : ℚ)) = fun r => (B_sr ⟨a, by omega⟩ r : ℚ) := by
          funext r; dsimp only [B_sw, rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        rw [hra]
      have hchol_sw : FPCholeskyInvTight B_sw (fun a b => getS s_sw (muTriAddr sb a b) 7)
          (fun a => getS s_sw (dEntryAddr sb a) 14) (i - 1) 384 0 (136 / 100) G :=
        ⟨by omega, hdet_sw_nz, hchol_sr.halpha_ge, hchol_sr.halpha_le, hchol_sr.hG_ge1, hchol_sr.hG_le, hchol_sr.hG_big,
          fun h0 => by rw [hsq_sw_lt 0 h0]; exact hchol_sr.hlow0 (by omega),
          fun h0 => by rw [hD_sw_eq 0 h0, hsq_sw_lt 0 h0]; exact hchol_sr.hD0_exact (by omega),
          fun a b ha hb => by rw [hmu_sw_lt a b ha hb]; exact hchol_sr.hmu a b (by omega) hb,
          fun a ha => by rw [hsq_sw_lt a (by omega), hsq_sw_lt (a + 1) ha]; exact hchol_sr.hlov a (by omega),
          fun a ha => by rw [hD_sw_eq a ha, hsq_sw_lt a ha]; exact hchol_sr.hD_err a (by omega),
          fun a b ha hb => by rw [hMU_sw_eq a ha b hb, hmu_sw_lt a b ha hb]; exact hchol_sr.hMU_err a b (by omega) hb,
          fun a ha ha0 => by rw [hMU_sw_eq a ha 0 ha0, hmu_sw_lt a 0 ha ha0]; exact hchol_sr.hMU0_err a (by omega) ha0⟩
      have hpot_lt : lllPot (lllPhi (gramMat (stateToMat sb m B_init s_sw))).toNat <
          lllPot (lllPhi (gramMat (stateToMat sb m B_init s))).toNat := by
        rw [hB_sw_eq]
        change lllPot (lllPhi (gramMat B_sw)).toNat < lllPot (lllPhi (gramMat B0)).toNat
        have hpos_sw : 0 < lllPhi (gramMat B_sw) := lllPhi_pos B_sw hdet_sw_nz
        have hpos_0 : 0 < lllPhi (gramMat B0) := lllPhi_pos B0 hchol.hdet
        have hdrop_int : (1000 : Int) * lllPhi (gramMat B_sw) < 991 * lllPhi (gramMat B0) := by
          rw [← hphi_sr]; exact hsw_math.1
        exact lllPot_lt_of_drop (by omega) (by omega)
      have hbD_sw_le : ∀ t ≤ hi, bD (gramMat B_sw) t ≤ bD (gramMat B_init) t := fun t ht => by
        by_cases hti : t = i
        · subst hti
          have hmem : t ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr ⟨hi1, hik⟩
          have hrest_pos : 0 < ∏ m ∈ (Finset.Ico 1 k).erase t, bD (gramMat B_sr) m :=
            Finset.prod_pos fun m hm => by
              have hm' := Finset.mem_Ico.mp (Finset.mem_of_mem_erase hm)
              have hq := bD_eq_prod_gsSqQ B_sr (by rw [hdet_sr]; exact hchol.hdet) (by omega : m ≤ k)
              have hp : (0 : ℚ) < ∏ r : Fin m, gsSqQ B_sr r.val (by omega) :=
                Finset.prod_pos fun r _ => (bStar_props B_sr (by rw [hdet_sr]; exact hchol.hdet) r.val (by omega)).2.1
              exact_mod_cast (hq.symm ▸ hp)
          have hphi_sw_eq : lllPhi (gramMat B_sw) = bD (gramMat B_sw) t * ∏ m ∈ (Finset.Ico 1 k).erase t, bD (gramMat B_sr) m := by
            unfold lllPhi; rw [← Finset.mul_prod_erase _ _ hmem]; congr 1
            exact Finset.prod_congr rfl fun m hm =>
              bD_rowSwap_adj_ne B_sr hi1 hik (by have := (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hm)).2; omega)
                (Finset.ne_of_mem_erase hm)
          have hphi_sr_eq : lllPhi (gramMat B_sr) = bD (gramMat B_sr) t * ∏ m ∈ (Finset.Ico 1 k).erase t, bD (gramMat B_sr) m := by
            unfold lllPhi; rw [← Finset.mul_prod_erase _ _ hmem]
          have hdrop := hsw_math.1
          change (1000 : Int) * lllPhi (gramMat B_sw) < 991 * lllPhi (gramMat B_sr) at hdrop
          rw [hphi_sw_eq, hphi_sr_eq] at hdrop
          have hb_lt : bD (gramMat B_sw) t ≤ bD (gramMat B_sr) t := by
            have hmul_lt : ((1000 : Int) * bD (gramMat B_sw) t) * (∏ m ∈ (Finset.Ico 1 k).erase t, bD (gramMat B_sr) m) <
                ((991 : Int) * bD (gramMat B_sr) t) * (∏ m ∈ (Finset.Ico 1 k).erase t, bD (gramMat B_sr) m) := by
              simpa only [mul_assoc] using hdrop
            have h1 : (1000 : Int) * bD (gramMat B_sw) t < 991 * bD (gramMat B_sr) t :=
              lt_of_mul_lt_mul_right hmul_lt hrest_pos.le
            have h2 : 0 ≤ bD (gramMat B_sw) t := by
              have hq := bD_eq_prod_gsSqQ B_sw hdet_sw_nz (by omega : t ≤ k)
              have hp : (0 : ℚ) ≤ ∏ r : Fin t, gsSqQ B_sw r.val (by omega) :=
                Finset.prod_nonneg fun r _ => (bStar_props B_sw hdet_sw_nz r.val (by omega)).2.1.le
              exact_mod_cast (hq.symm ▸ hp)
            omega
          exact hb_lt.trans ((hbD_sr_eq t ht).le.trans (hbD_blk t ht))
        · rw [bD_rowSwap_adj_ne B_sr hi1 hik (by omega) hti, hbD_sr_eq t ht]
          exact hbD_blk t ht
      have hspan_sw : ∀ r (hr : r < k), lo ≤ r → r < hi →
          ∃ c : Fin k → Int, (∀ j : Fin k, hi ≤ j.val → c j = 0) ∧
            ∀ t : Fin k, B_sw ⟨r, hr⟩ t = ∑ j : Fin k, c j * B_init j t := by
        intro r hr hlor hrhi
        dsimp only [B_sw, rowSwap]
        by_cases h1 : (⟨r, hr⟩ : Fin k) = ⟨i - 1, by omega⟩
        · rw [h1, Equiv.swap_apply_left]; exact hspan_sr i hik (by omega) hihi
        · by_cases h2 : (⟨r, hr⟩ : Fin k) = ⟨i, hik⟩
          · rw [h2, Equiv.swap_apply_right]; exact hspan_sr (i - 1) (by omega) (by omega) (by omega)
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hspan_sr r hr hlor hrhi
      exact ⟨by dsimp only [LLLMathInvTight]; rw [hB_sw_eq]; exact ⟨hlat_sw, hdet_sw_abs, hfix_sw, hgs_sw, hrowS_sw, hB254_sw, hchol_sw, hspan_sw, hbD_sw_le⟩,
        hpot_lt⟩
    · -- Pass branch (`i = lo ∨ ¬swapCond`)
      intro s_st hpass hme_st hMU_st hD_st
      clear hlov_fit hG1_fit hT1_fit hP1_fit hM1_fit hG0_fit hT0_fit hsr_fit hM1_one
      have hi_k : i * k + k ≤ 65 * 65 := by have h := Nat.mul_le_mul (show i + 1 ≤ 65 by omega) hk65; rw [Nat.add_mul, Nat.one_mul] at h; exact h
      have hi_tri : i * (i - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega)
      have hB_st_eq : stateToMat sb m B_init s_st = B_sr := by
        rw [← hB_c1]; funext r c
        dsimp only [stateToMat]; split_ifs with hrm
        · have hmul : r.val * k + c.val < 65 * 65 := by have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
          exact getS_congr fun w hw => hme_st _ (by unfold bEntryAddr OFF_PB0; omega) (by
            unfold LovTestMod StoreRowMod bEntryAddr fpSlotAddr muTriAddr dEntryAddr OFF_PB0 OFF_FP_TB OFF_DIVTMP OFF_MU OFF_D
            rintro ((h|h)|(h|⟨j, hj, h⟩|h)) <;> omega)
        · rfl
      have hdet_sr_abs : |(Matrix.of B_sr).det| = |(Matrix.of B_init).det| := by rw [hdet_sr, hdet_eq]
      have hgs_sr_le : ∀ l (hl : l < k), gsSqQ B_sr l hl ≤ M_sq := fun l hl => by rw [hgs_sr l hl]; exact hgs_le l hl
      have hD0_exact : i = 0 → getS s_st (dEntryAddr sb 0) 14 = gramMat B_sr ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ 384 := by
        intro hi0; subst hi0; rw [hD_st]
        have h0 := fpCholRShift_matches_def' B_sr G1 MU0 D0 (mode := 1) (sh2 := 0) hik le_rfl hG1_gram 0 (by decide)
        simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.sub_zero] using h0
      refine ⟨fun ⟨_, h, _⟩ => (h rfl).elim, fun _ => ?_⟩
      have hMU_st_old : ∀ a < i, ∀ b < a, getS s_st (muTriAddr sb a b) 7 = MU0 a b := fun a ha b hb => by
        have ha_tri : a * (a - 1) / 2 + b < 2080 := by have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
        have h1 : getS s_st (muTriAddr sb a b) 7 = getS s_c1 (muTriAddr sb a b) 7 :=
          getS_congr fun w hw => hme_st _ (by unfold muTriAddr OFF_MU; omega) (by
            unfold LovTestMod StoreRowMod fpSlotAddr muTriAddr dEntryAddr OFF_MU OFF_FP_TB OFF_DIVTMP OFF_D
            rintro ((h|h)|(h|⟨j, hj, h⟩|h)) <;> try omega
            have hlt_idx : a * (a - 1) / 2 + b < i * (i - 1) / 2 + j := by
              have hle_a : a ≤ i - 1 := by omega
              have h1 : a * (a - 1) / 2 + b < a * (a - 1) / 2 + a := by omega
              have h2 : a * (a - 1) / 2 + a = a * (a + 1) / 2 := by
                rcases a with _ | a'
                · decide
                · have hev : 2 ∣ (a' + 1) * a' := (Nat.even_mul_pred_self (a' + 1)).two_dvd
                  obtain ⟨t, ht⟩ := hev
                  have h1' : (a' + 1) * (a' + 2) = 2 * (t + (a' + 1)) := by rw [Nat.mul_add, ht]; ring
                  simpa only [Nat.add_sub_cancel] using (show (a' + 1) * a' / 2 + (a' + 1) = (a' + 1) * (a' + 2) / 2 by
                    rw [ht, h1', Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)])
              have h3 : a * (a + 1) / 2 ≤ i * (i - 1) / 2 := by
                have := Nat.mul_le_mul hle_a (show a + 1 ≤ i by omega)
                rw [Nat.mul_comm (i - 1) i] at this; exact Nat.div_le_div_right this
              omega
            omega)
        have h2 : getS s_c1 (muTriAddr sb a b) 7 = getS s_sr (muTriAddr sb a b) 7 :=
          getS_congr fun w hw => hme_c1.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
            unfold CholMod muTriAddr OFF_MU OFF_R_ROW OFF_DIVTMP; omega)
        have ⟨hme_sr, _, _⟩ := hs_i1 (by omega)
        have h3 : getS s_sr (muTriAddr sb a b) 7 = getS s_c0 (muTriAddr sb a b) 7 :=
          getS_congr fun w hw => hme_sr.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
            unfold SizeRedMod bEntryAddr fpSlotAddr muTriAddr psiEntryAddr OFF_MU OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP OFF_PSI_ARR
            rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
        have h4 : getS s_c0 (muTriAddr sb a b) 7 = getS s (muTriAddr sb a b) 7 :=
          getS_congr fun w hw => hme_c0.rdW_eq (by unfold muTriAddr OFF_MU; omega) (by
            unfold CholMod muTriAddr OFF_MU OFF_R_ROW OFF_DIVTMP; omega)
        exact h1.trans (h2.trans (h3.trans h4))
      have hD_st_old : ∀ a < i, getS s_st (dEntryAddr sb a) 14 = D0 a := fun a ha => by
        have h1 : getS s_st (dEntryAddr sb a) 14 = getS s_c1 (dEntryAddr sb a) 14 :=
          getS_congr fun w hw => hme_st _ (by unfold dEntryAddr OFF_D; omega) (by
            unfold LovTestMod StoreRowMod fpSlotAddr dEntryAddr muTriAddr OFF_D OFF_FP_TB OFF_DIVTMP OFF_MU
            rintro ((h|h)|(h|⟨j, hj, h⟩|h)) <;> omega)
        have h2 : getS s_c1 (dEntryAddr sb a) 14 = getS s_sr (dEntryAddr sb a) 14 :=
          getS_congr fun w hw => hme_c1.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
            unfold CholMod dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
        have ⟨hme_sr, _, _⟩ := hs_i1 (by omega)
        have h3 : getS s_sr (dEntryAddr sb a) 14 = getS s_c0 (dEntryAddr sb a) 14 :=
          getS_congr fun w hw => hme_sr.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
            unfold SizeRedMod bEntryAddr fpSlotAddr dEntryAddr psiEntryAddr OFF_D OFF_PB0 OFF_FP_TB OFF_BTMP OFF_MU_ROW OFF_DIVTMP OFF_PSI_ARR
            rintro (h|h|h|h|h|⟨_, h⟩) <;> omega)
        have h4 : getS s_c0 (dEntryAddr sb a) 14 = getS s (dEntryAddr sb a) 14 :=
          getS_congr fun w hw => hme_c0.rdW_eq (by unfold dEntryAddr OFF_D; omega) (by
            unfold CholMod dEntryAddr OFF_D OFF_R_ROW OFF_MU OFF_DIVTMP; omega)
        exact h1.trans (h2.trans (h3.trans h4))
      have hfix_sr : ∀ r (hr : r < k), (r < lo ∨ hi ≤ r) → B_sr ⟨r, hr⟩ = B_init ⟨r, hr⟩ := fun r hr hdisj => by
        rw [hoth_sr r hr (by omega)]; exact hfix r hr hdisj
      have hlow0_st : (1 : ℚ) ≤ G 0 * gsSqS B_sr 0 (by omega) 0 := by
        by_cases hi0 : i = 0
        · subst hi0; rw [gsSqS_zero]
          have hpos : 0 < bD (gramMat B_sr) 1 := bD_gram_pos B_sr hchol_sr.hdet (by omega)
          have hgs0 : gsSqQ B_sr 0 (by omega) = (bD (gramMat B_sr) 1 : ℚ) := by
            rw [gsSqQ_eq_bD_div B_sr hchol_sr.hdet (by omega), bD_zero]; norm_num
          have h1 : (1 : ℚ) ≤ gsSqQ B_sr 0 (by omega) := by rw [hgs0]; exact_mod_cast (by omega : (1 : Int) ≤ bD (gramMat B_sr) 1)
          exact one_le_mul_of_one_le_of_one_le (hchol_sr.hG_ge1 0) h1
        · exact hchol_sr.hlow0 (by omega)
      have hD0_st : (getS s_st (dEntryAddr sb 0) 14 : ℚ) / (2 : ℚ) ^ 384 = gsSqS B_sr 0 (by omega) 0 := by
        by_cases hi0 : i = 0
        · subst hi0; rw [hD0_exact rfl, show (384 : Nat) = 384 - 0 from rfl, gram_shift_div_pow (Nat.zero_le 384), gsSqS_zero]
          have := gsR_self B_sr hchol_sr.hdet hik
          have hch := gsR_eq_cholesky B_sr hik hik
          simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
          rw [← this, hch]; norm_num
        · rw [hD_st_old 0 (by omega)]; exact hchol_sr.hD0_exact (by omega)
      have hlov_and_Di : (1 ≤ i → gsSqS B_sr (i - 1) (by omega) 0 * G (i - 1) ≤ (136 / 100 : ℚ) * gsSqS B_sr i hik 0 * G i) ∧
          |(getS s_st (dEntryAddr sb i) 14 : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_sr i hik 0| ≤
            (G i * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr i hik 0 := by
        by_cases hi0 : i = 0
        · subst hi0; refine ⟨fun h => by omega, ?_⟩
          rw [hD0_st, sub_self, abs_zero]
          exact mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hchol_sr.hG_ge1 0]) (by positivity)) (by positivity))
            (gsSqS_pos B_sr hchol_sr.hdet hik 0).le
        · have hi1 : 1 ≤ i := by omega
          by_cases h_eq_lo : i = lo
          · subst h_eq_lo
            obtain ⟨hL_min, hL_gap⟩ := P.hlo_gap hi1 hihi
            have hL_le : L_lo_sq ≤ gsSqQ B_sr i hik := hL_min B_sr (sameRowLat_trans hlat_sr hlat) hfix_sr
            have hgs_im1_eq : gsSqS B_sr (i - 1) (by omega) 0 = gsSqS B_init (i - 1) (by omega) 0 := by
              have hb_init : ∀ t (ht : t < i), bStar B_sr t (by omega) = bStar B_init t (by omega) := by
                intro t; induction t using Nat.strong_induction_on with
                | ind t iht =>
                  intro ht; funext c
                  conv_lhs => rw [bStar]
                  conv_rhs => rw [bStar]
                  dsimp only; rw [congrFun (hfix_sr t (by omega) (Or.inl ht)) c]; congr 1
                  refine Finset.sum_congr rfl fun u _ => ?_
                  have hrt : (fun r => (B_sr ⟨t, by omega⟩ r : ℚ)) = fun r => (B_init ⟨t, by omega⟩ r : ℚ) := by
                    funext r; rw [congrFun (hfix_sr t (by omega) (Or.inl ht)) r]
                  rw [iht u.val u.isLt (by omega), hrt]
              unfold gsSqS gsSqQ; rw [hb_init (i - 1) (by omega)]
            have hlov_lo : gsSqS B_sr (i - 1) (by omega) 0 * G (i - 1) ≤ (136 / 100 : ℚ) * gsSqS B_sr i hik 0 * G i := by
              rw [hgs_im1_eq]
              refine hL_gap.trans ?_
              have hgs_eq : gsSqS B_sr i hik 0 = gsSqQ B_sr i hik := by unfold gsSqS; rw [pow_zero, div_one]
              rw [hgs_eq]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL_le (by norm_num)) (by linarith only [hchol_sr.hG_ge1 i])
            refine ⟨fun _ => hlov_lo, ?_⟩
            rw [hD_st]
            calc |(fpCholRShift G1 MU0 D0 i i : ℚ) / (2 : ℚ) ^ 384 - gsSqS B_sr i hik 0|
                ≤ (73 / 100 : ℚ) * (G (i - 1) * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr (i - 1) (by omega) 0 := hred1.2.2 hi1
              _ = (73 / 100 : ℚ) * ((37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * (gsSqS B_sr (i - 1) (by omega) 0 * G (i - 1)) := by ring
              _ ≤ (73 / 100 : ℚ) * ((37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * ((136 / 100 : ℚ) * gsSqS B_sr i hik 0 * G i) :=
                  mul_le_mul_of_nonneg_left hlov_lo (by positivity)
              _ = ((73 / 100 : ℚ) * (136 / 100 : ℚ)) * ((G i * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr i hik 0) := by ring
              _ ≤ 1 * ((G i * (37 / 10 : ℚ) ^ i / (2 : ℚ) ^ 384) * gsSqS B_sr i hik 0) :=
                  mul_le_mul_of_nonneg_right (by norm_num)
                    (mul_nonneg (div_nonneg (mul_nonneg (by linarith only [hchol_sr.hG_ge1 i]) (by positivity)) (by positivity))
                      (gsSqS_pos B_sr hchol_sr.hdet hik 0).le)
              _ = _ := one_mul _
          · have hge := not_lt.mp (hpass.resolve_left h_eq_lo)
            have hlov := fp_lovasz_sound_tight hchol_sr hi1 hik
              (by rw [P.hG_const i (by omega), P.hG_const (i - 1) (by omega)])
              (hred_sr (i - 1) (by omega)) (hred1.2.2 hi1) (hred1.1 (i - 1) (by omega)).2
            obtain ⟨hlov_ok, hDi_ok⟩ := hlov.2 hge
            exact ⟨fun _ => hlov_ok, by rw [hD_st]; exact hDi_ok⟩
      have hchol_next : FPCholeskyInvTight B_sr (fun a b => getS s_st (muTriAddr sb a b) 7)
          (fun a => getS s_st (dEntryAddr sb a) 14) (i + 1) 384 0 (136 / 100) G := by
        refine ⟨by omega, hchol_sr.hdet, hchol_sr.halpha_ge, hchol_sr.halpha_le,
          hchol_sr.hG_ge1, hchol_sr.hG_le, hchol_sr.hG_big, fun _ => hlow0_st, fun _ => hD0_st, ?_, ?_, ?_, ?_, ?_⟩
        · intro a b ha hb
          by_cases hai : a < i
          · exact hchol_sr.hmu a b hai hb
          · have hae : a = i := by omega
            subst hae; exact hred_sr b hb
        · intro a ha
          by_cases hai : a + 1 < i
          · exact hchol_sr.hlov a hai
          · have hae : a = i - 1 := by omega
            subst hae
            simpa only [show i - 1 + 1 = i by omega] using hlov_and_Di.1 (by omega)
        · intro a ha
          by_cases hai : a < i
          · rw [hD_st_old a hai]; exact hchol_sr.hD_err a hai
          · have hae : a = i := by omega
            subst hae; exact hlov_and_Di.2
        · intro a b ha hb
          by_cases hai : a < i
          · rw [hMU_st_old a hai b hb]; exact hchol_sr.hMU_err a b hai hb
          · have hae : a = i := by omega
            subst hae; rw [hMU_st b hb]; exact (hred1.1 b hb).2
        · intro a ha ha0
          by_cases hai : a < i
          · rw [hMU_st_old a hai 0 ha0]; exact hchol_sr.hMU0_err a hai ha0
          · have hae : a = i := by omega
            subst hae; rw [hMU_st 0 ha0]; exact hred1.2.1 ha0
      have hrowS_next : ∀ r (hr : r < hi) (hrk : r < k), rowSqS B_sr r hrk 0 ≤ S1 ^ 2 := fun r hr hrk => by
        by_cases hri : r ≤ i
        · exact hrowS_sr r hri
        · have hreq : rowSqQ B_sr r hrk = rowSqQ B0 r hrk := by
            rw [rowSqQ_eq_sum, rowSqQ_eq_sum]
            exact Finset.sum_congr rfl fun c _ => by rw [congrFun (hoth_sr r hrk (by omega)) c]
          unfold rowSqS; rw [hreq]; exact hrowS r hr hrk
      have hB254_next : ∀ r (hr : r < hi) (hrk : r < k), ∀ c : Fin k, |(B_sr ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156 := fun r hr hrk c => by
        by_cases hri : r = i
        · subst hri; exact h254_sr c
        · rw [congrFun (hoth_sr r hrk hri) c]; exact hB254 r hr hrk c
      refine ⟨by dsimp only [LLLMathInvTight]; rw [hB_st_eq]; exact ⟨sameRowLat_trans hlat_sr hlat, hdet_sr_abs, hfix_sr, hgs_sr_le, hrowS_next, hB254_next, hchol_next, hspan_sr, fun t ht => (hbD_sr_eq t ht).le.trans (hbD_blk t ht)⟩, ?_⟩
      rw [hB_st_eq, hphi_sr]

/-- **Tight Step 0 RV64IM-to-Math `0.99-LLL` Specification (`fpLLLRange_tight_spec`):**
Covers `M_sq ≤ 2^302`, `S1 ≤ 2^156`, `G_hi = 2^50`, `k ≤ 65` with **0 RV64IM instr changes**. -/
theorem fpLLLRange_tight_spec {regions : MemoryRegions} {image : Image}
    {myBase sb k m lo hi maxSwaps ret : Nat} {L : Step0LLLBases} {s0 : State}
    {B_init : Fin k → Fin k → Int}
    {M_sq S1 G_sqrt L_lo_sq : ℚ} {G : Nat → ℚ}
    (hslice : SliceAt image myBase (fpLLLRangeCode myBase L))
    (hL : L.SlicesOk image) (hmy : myBase + 89 < 2 ^ 17)
    (mem : Step0Mem regions image sb)
    (P : LLLTightParams m lo hi B_init M_sq S1 G_sqrt L_lo_sq G)
    (hB0_eq : stateToMat sb m B_init s0 = B_init)
    (hchol0 : FPCholeskyInvTight B_init (fun a b => getS s0 (muTriAddr sb a b) 7)
      (fun a => getS s0 (dEntryAddr sb a) 14) lo 384 0 (136 / 100) G)
    (hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ M_sq)
    (hrow0 : ∀ r (hr : r < hi) (hrk : r < k), rowSqS B_init r hrk 0 ≤ S1 ^ 2)
    (hB156_0 : ∀ r (hr : r < hi) (hrk : r < k), ∀ c : Fin k, |(B_init ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 156)
    (hpot0 : lllPot (lllPhi (gramMat B_init)).toNat ≤ maxSwaps)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 k)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 lo)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 hi)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 0)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 0) :
    ∃ sf : State, GuardedRunsLe regions image s0 sf
        ((2 * maxSwaps + (hi - lo)) * LLL_ITER_CYC + 100)
        ((2 * maxSwaps + (hi - lo)) * LLL_ITER_CYC + 100) ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (LLLRangeMod sb k lo hi 0) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s0.getReg r) ∧
      sf.getReg .x10 = 0#64 ∧
      LLLMathInvTight sb m lo hi B_init M_sq S1 G hi sf := by
  have hk65 := P.hk65; have hhi_m := P.hhi_m; have hm_k := P.hm_k; have hsb := mem.hsb_lt
  let C : LLLLoopContract sb k lo hi 0 0 := lllTightContract mem P
  have hinit_ok : ∀ st, (∀ a < 2 ^ 64, ¬(sb + OFF_S0_STK ≤ a ∧ a < sb + OFF_S0_STK + 72) → rdW st a = rdW s0 a) →
      C.Inv lo st ∧ C.pot st ≤ maxSwaps := by
    intro st hst
    have hBst : stateToMat sb m B_init st = B_init := by
      rw [← hB0_eq]; funext r c; dsimp only [stateToMat]; split_ifs with hrm
      · have hmul : r.val * k + c.val < 65 * 65 := by have := Nat.mul_le_mul (show r.val ≤ 64 by omega) hk65; omega
        exact getS_congr fun w hw => hst _ (by unfold bEntryAddr OFF_PB0; omega) (by unfold bEntryAddr OFF_PB0 OFF_S0_STK; omega)
      · rfl
    have hlo65 : lo ≤ 65 := by have := P.hlo_hi; omega
    have hD_st : ∀ a < lo, getS st (dEntryAddr sb a) 14 = getS s0 (dEntryAddr sb a) 14 := fun a ha =>
      getS_congr fun w hw => hst _ (by unfold dEntryAddr OFF_D; omega) (by unfold dEntryAddr OFF_D OFF_S0_STK; omega)
    have hMU_st' : ∀ a < lo, ∀ b < a, getS st (muTriAddr sb a b) 7 = getS s0 (muTriAddr sb a b) 7 := fun a ha b hb => by
      have htri : a * (a - 1) / 2 + b < 2080 := by have : a * (a - 1) ≤ 64 * 63 := Nat.mul_le_mul (by omega) (by omega); omega
      exact getS_congr fun w hw => hst _ (by unfold muTriAddr OFF_MU; omega) (by unfold muTriAddr OFF_MU OFF_S0_STK; omega)
    have hchol_st : FPCholeskyInvTight B_init (fun a b => getS st (muTriAddr sb a b) 7)
        (fun a => getS st (dEntryAddr sb a) 14) lo 384 0 (136 / 100) G :=
      ⟨hchol0.hi, hchol0.hdet, hchol0.halpha_ge, hchol0.halpha_le, hchol0.hG_ge1, hchol0.hG_le, hchol0.hG_big,
        hchol0.hlow0,
        fun h0 => by rw [hD_st 0 h0]; exact hchol0.hD0_exact h0,
        hchol0.hmu, hchol0.hlov,
        fun a ha => by rw [hD_st a ha]; exact hchol0.hD_err a ha,
        fun a b ha hb => by rw [hMU_st' a ha b hb]; exact hchol0.hMU_err a b ha hb,
        fun a ha ha0 => by rw [hMU_st' a ha 0 ha0]; exact hchol0.hMU0_err a ha ha0⟩
    refine ⟨?_, ?_⟩
    · dsimp only [C, lllTightContract, LLLMathInvTight]; rw [hBst]
      exact ⟨sameRowLat_refl B_init, rfl, fun _ _ _ => rfl, hgs0, hrow0, hB156_0, hchol_st,
        fun r hr _ _ => ⟨fun u => if u = ⟨r, hr⟩ then 1 else 0,
          fun u hu => ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
          fun t => by
            rw [Finset.sum_eq_single ⟨r, hr⟩]
            · simp only [↓reduceIte, one_mul]
            · intro u _ hne; simp only [hne, ↓reduceIte, zero_mul]
            · intro h; exact (h (Finset.mem_univ _)).elim⟩,
        fun _ _ => le_rfl⟩
    · dsimp only [C, lllTightContract]; rw [hBst]; exact hpot0
  have hE_mono : ∀ st1 st2, st1.mem = st2.mem → C.Early st1 → C.Early st2 := fun _ _ _ h => h
  have hI_mono : ∀ st1 st2, st1.mem = st2.mem → C.Inv hi st1 → C.Inv hi st2 := fun st1 st2 hmem hI => by
    have hB : stateToMat sb m B_init st2 = stateToMat sb m B_init st1 := by
      funext r c; dsimp only [stateToMat]; split_ifs
      · exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
      · rfl
    have hMU : (fun a b => getS st2 (muTriAddr sb a b) 7) = fun a b => getS st1 (muTriAddr sb a b) 7 := by
      funext a b; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    have hD : (fun a => getS st2 (dEntryAddr sb a) 14) = fun a => getS st1 (dEntryAddr sb a) 14 := by
      funext a; exact getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmem]
    dsimp only [C, lllTightContract, LLLMathInvTight] at hI ⊢; rw [hB, hMU, hD]; exact hI
  obtain ⟨sf, hrun, hpc', hme', hcs', hpost⟩ :=
    fpLLLRange_spec_gen hslice hL hmy mem P.hk1 P.hk65 P.hlo_hi (by omega) (Nat.zero_le 384) (Nat.zero_le 1) hret C
      hinit_ok hE_mono hI_mono hpc hra hx10 hx11 hx12 hx13 hx14 hx15
  rcases hpost with ⟨hx, hI⟩ | ⟨_, _, hE⟩
  · exact ⟨sf, hrun, hpc', hme', hcs', hx, by dsimp only [C, lllTightContract] at hI; exact hI⟩
  · exact False.elim hE

end Submission.Step0
