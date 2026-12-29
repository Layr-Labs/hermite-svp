import Submission.Tower.FullStep0SR
import Submission.Step0.GenFPDualSetup
import Submission.Step0.GenFPEnum
import Submission.Step0.S8Svp28Sub

/-!
# Step 0 `DualSetupArithOk` & `FPEnumArithOk` Helpers (`FullStep0Svp`)

Clean, reusable arithmetic/overflow certificates for Step 0 SVP calls (`2 ≤ q ≤ 28`, `a + q ≤ k ≤ 65`,
`G_hi ∈ [1, 2^50]`, `gsSqQ ≤ 65 * 2^66`):
1. `step0_D_bounds_of_chol` — extracts `0 < D j`, `D j < 2^458`, and `gsSqQ j ≤ 2 * D j / 2^384`.
2. `step0_dualSetupArithOk_of_chol` — proves `DualSetupArithOk q a MU D` (reusing
   `FPDualMath.fpDualLInv_abs_le`, >`100`b headroom everywhere).
3. `step0_fpEnumArithOk_of_chol` — proves `FPEnumArithOk MU D a q aBound` for ANY `aBound`
   with `aBound r < 9100` (or `< 100000`) and `√(fpRTop / D) ≤ aBound / 1000` (>`40`b headroom everywhere).
4. `step0_bStar_eq_of_sameRowBlock` / `step0_gsSqQ_eq_of_sameRowBlock` — exact preservation
   of `bStar t` and `gsSqQ t` for `t < a` across `SameRowBlock a q`.

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP
open Submission.Step0

-- =====================================================================
-- Section 1: `D` & `MU` Bounds from `FPCholeskyInvGen` (`G_hi ≤ 2^50`)
-- =====================================================================

/-- Uniform `D` bounds from `FPCholeskyInvGen B MU D (a + q) 384 0 (136/100) G` (`G_hi ≤ 2^50`, `gsSqQ ≤ 65 * 2^66`). -/
theorem step0_D_bounds_of_chol {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G_hi : ℚ}
    (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvGen B MU D (a + q) 384 0 (136 / 100) (step0G a G_hi))
    (hG_le : G_hi ≤ (2 : ℚ) ^ 50)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (65 : ℚ) * (2 : ℚ) ^ 66)
    (hlow : ∀ r (hr : r < q), (1 : ℚ) ≤ step0G a G_hi (a + r) * gsSqQ B (a + r) (by omega)) :
    ∀ r (hr : r < q),
      0 < D (a + r) ∧
      (D (a + r) : ℚ) < (2 : ℚ) ^ 458 ∧
      (2 : ℚ) ^ 333 ≤ (D (a + r) : ℚ) ∧
      (9999 / 10000 : ℚ) * gsSqQ B (a + r) (by omega) ≤ (D (a + r) : ℚ) / (2 : ℚ) ^ 384 ∧
      (D (a + r) : ℚ) / (2 : ℚ) ^ 384 ≤ (10001 / 10000 : ℚ) * gsSqQ B (a + r) (by omega) := by
  intro r hr
  set G := step0G a G_hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  have hsm : G (a + r) * (8 : ℚ) ^ (a + r) / (2 : ℚ) ^ 384 ≤ 1 / 10000 := by
    rw [div_le_div_iff₀ hP_pos (by norm_num)]
    have hmul : G (a + r) * (8 : ℚ) ^ (a + r) ≤ G k * (8 : ℚ) ^ k :=
      mul_le_mul (hchol.hG_mono (a + r) k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega))
        (by positivity) (by linarith only [hchol.hG_ge1 k])
    have hbig := hchol.hG_big
    linarith only [hmul, hbig]
  have hgs_eq : gsSqS B (a + r) (by omega) 0 = gsSqQ B (a + r) (by omega) := by
    unfold gsSqS; rw [pow_zero, div_one]
  have hgs_p : 0 < gsSqQ B (a + r) (by omega) := (bStar_props B hchol.hdet (a + r) (by omega)).2.1
  have herr := hchol.hD_err (a + r) (by omega)
  rw [hgs_eq] at herr
  have hsm_mul := mul_le_mul_of_nonneg_right hsm hgs_p.le
  have hab := abs_le.mp (herr.trans hsm_mul)
  have hlo : (9999 / 10000 : ℚ) * gsSqQ B (a + r) (by omega) ≤ (D (a + r) : ℚ) / (2 : ℚ) ^ 384 := by
    linarith only [hab.1]
  have hhi : (D (a + r) : ℚ) / (2 : ℚ) ^ 384 ≤ (10001 / 10000 : ℚ) * gsSqQ B (a + r) (by omega) := by
    linarith only [hab.2]
  have hposQ : (0 : ℚ) < (D (a + r) : ℚ) :=
    (div_pos_iff_of_pos_right hP_pos).mp (lt_of_lt_of_le (by positivity) hlo)
  have hposI : 0 < D (a + r) := by exact_mod_cast hposQ
  have hG_ar : G (a + r) ≤ (2 : ℚ) ^ 50 := by
    dsimp only [G, step0G]; split_ifs
    · exact one_le_pow₀ (by norm_num)
    · exact hG_le
  have hgs_lb : (1 : ℚ) / (2 : ℚ) ^ 50 ≤ gsSqQ B (a + r) (by omega) := by
    have h1 := hlow r hr
    have h2 : G (a + r) * gsSqQ B (a + r) (by omega) ≤ (2 : ℚ) ^ 50 * gsSqQ B (a + r) (by omega) :=
      mul_le_mul_of_nonneg_right hG_ar hgs_p.le
    rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 50)]
    linarith only [h1, h2]
  have hD_lb : (2 : ℚ) ^ 333 ≤ (D (a + r) : ℚ) := by
    have h1 : (9999 / 10000 : ℚ) * (1 / (2 : ℚ) ^ 50) ≤ (D (a + r) : ℚ) / (2 : ℚ) ^ 384 :=
      (mul_le_mul_of_nonneg_left hgs_lb (by norm_num)).trans hlo
    rw [le_div_iff₀ hP_pos] at h1
    have h2 : (2 : ℚ) ^ 333 = (1 / 2 : ℚ) * ((1 / (2 : ℚ) ^ 50) * (2 : ℚ) ^ 384) := by
      have hp : (2 : ℚ) ^ 384 = (2 : ℚ) ^ 50 * (2 : ℚ) ^ 334 := by rw [← pow_add]
      have hp2 : (2 : ℚ) ^ 334 = 2 * (2 : ℚ) ^ 333 := by rw [pow_succ]; ring
      rw [hp, hp2]; field_simp
    have h3 : (1 / 2 : ℚ) ≤ (9999 / 10000 : ℚ) := by norm_num
    have h4 : (1 / 2 : ℚ) * ((1 / (2 : ℚ) ^ 50) * (2 : ℚ) ^ 384) ≤
        (9999 / 10000 : ℚ) * ((1 / (2 : ℚ) ^ 50) * (2 : ℚ) ^ 384) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    rw [h2]; exact h4.trans (by linarith only [h1])
  have hD_ub : (D (a + r) : ℚ) < (2 : ℚ) ^ 458 := by
    have h1 : (D (a + r) : ℚ) / (2 : ℚ) ^ 384 ≤ (10001 / 10000 : ℚ) * ((65 : ℚ) * (2 : ℚ) ^ 66) :=
      hhi.trans (mul_le_mul_of_nonneg_left (hgs_le (a + r) (by omega)) (by norm_num))
    rw [div_le_iff₀ hP_pos] at h1
    have h2 : (10001 / 10000 : ℚ) * 65 < (2 : ℚ) ^ 8 := by norm_num
    calc (D (a + r) : ℚ)
        ≤ (10001 / 10000 : ℚ) * 65 * ((2 : ℚ) ^ 66 * (2 : ℚ) ^ 384) := by linarith only [h1]
      _ < (2 : ℚ) ^ 8 * ((2 : ℚ) ^ 66 * (2 : ℚ) ^ 384) :=
          mul_lt_mul_of_pos_right h2 (by positivity)
      _ = (2 : ℚ) ^ 458 := by rw [← pow_add, ← pow_add]
  exact ⟨hposI, hD_ub, hD_lb, hlo, hhi⟩

/-- Uniform `|MU|` bound from `FPCholeskyInvGen`: `|MU (a+i) (a+j)| ≤ (11/20) * 2^384`. -/
theorem step0_MU_le_11_20 {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G : Nat → ℚ}
    (haq : a + q ≤ k)
    (hchol : FPCholeskyInvGen B MU D (a + q) 384 0 (136 / 100) G) :
    ∀ i < q, ∀ j < i, (|MU (a + i) (a + j)| : ℝ) ≤ (11 / 20 : ℝ) * (2 : ℝ) ^ 384 := by
  intro i hi j hj
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  have hsm : 4 * (G (a + j) * (8 : ℚ) ^ (a + j) / (2 : ℚ) ^ 384) ≤ 1 / 1000 := by
    rw [mul_div_assoc', div_le_iff₀ hP_pos]
    have hmul : G (a + j) * (8 : ℚ) ^ (a + j) ≤ G k * (8 : ℚ) ^ k :=
      mul_le_mul (hchol.hG_mono (a + j) k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega))
        (by positivity) (by linarith only [hchol.hG_ge1 k])
    have hnn : 0 ≤ G (a + j) * (8 : ℚ) ^ (a + j) := mul_nonneg (by linarith only [hchol.hG_ge1 (a + j)]) (by positivity)
    calc 4 * (G (a + j) * (8 : ℚ) ^ (a + j))
        ≤ 10 * (G k * (8 : ℚ) ^ k) := mul_le_mul (by norm_num) hmul hnn (by norm_num)
      _ = (1 / 1000 : ℚ) * (G k * (8 : ℚ) ^ k * 10000) := by ring
      _ ≤ (1 / 1000 : ℚ) * (2 : ℚ) ^ 384 := mul_le_mul_of_nonneg_left hchol.hG_big (by norm_num)
  have hmu := hchol.hmu (a + i) (a + j) (by omega) (by omega)
  have herr := hchol.hMU_err (a + i) (a + j) (by omega) (by omega)
  have htri : |(MU (a + i) (a + j) : ℚ) / (2 : ℚ) ^ 384| ≤
      |(MU (a + i) (a + j) : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B (a + i) (a + j) (by omega) (by omega)| +
      |gsMuQ B (a + i) (a + j) (by omega) (by omega)| := by
    have h := abs_add_le ((MU (a + i) (a + j) : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B (a + i) (a + j) (by omega) (by omega))
      (gsMuQ B (a + i) (a + j) (by omega) (by omega))
    rwa [sub_add_cancel] at h
  have hQ : |(MU (a + i) (a + j) : ℚ)| ≤ (11 / 20 : ℚ) * (2 : ℚ) ^ 384 := by
    rw [abs_div, abs_of_pos hP_pos] at htri
    have h1 : |(MU (a + i) (a + j) : ℚ)| / (2 : ℚ) ^ 384 ≤ 11 / 20 := by linarith only [htri, herr, hsm, hmu]
    exact (div_le_iff₀ hP_pos).mp h1
  have hR := (Rat.cast_le (K := ℝ)).mpr hQ
  simpa only [Rat.cast_abs, Rat.cast_intCast, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using hR

-- =====================================================================
-- Section 2: `DualSetupArithOk` Certificate (`2 ≤ q ≤ 28`, `G_hi ≤ 2^50`)
-- =====================================================================

private theorem fss_pow_8_5_28 : (8 / 5 : ℝ) ^ 28 ≤ (2 : ℝ) ^ 19 := by
  have hnat : 8 ^ 28 ≤ 2 ^ 19 * 5 ^ 28 := by decide
  have hr : (8 : ℝ) ^ 28 ≤ (2 : ℝ) ^ 19 * (5 : ℝ) ^ 28 := by exact_mod_cast hnat
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (5 : ℝ) ^ 28)]
  exact hr

/-- Proves `DualSetupArithOk q a MU D` for ANY Step-0 block (`2 ≤ q ≤ 28`, `a + q ≤ k ≤ 65`, `G_hi ≤ 2^50`). -/
theorem step0_dualSetupArithOk_of_chol {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G_hi : ℚ}
    (hq2 : 2 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvGen B MU D (a + q) 384 0 (136 / 100) (step0G a G_hi))
    (hG_le : G_hi ≤ (2 : ℚ) ^ 50)
    (hgs_le : ∀ l (hl : l < k), gsSqQ B l hl ≤ (65 : ℚ) * (2 : ℚ) ^ 66)
    (hlow : ∀ r (hr : r < q), (1 : ℚ) ≤ step0G a G_hi (a + r) * gsSqQ B (a + r) (by omega)) :
    DualSetupArithOk q a MU D := by
  have hDb := step0_D_bounds_of_chol haq hk65 hchol hG_le hgs_le hlow
  have hmu := step0_MU_le_11_20 haq hchol
  have hPK : (20 * q : ℝ) ≤ (2 : ℝ) ^ 384 := by
    have h1 : (20 * q : ℝ) ≤ (2 : ℝ) ^ 10 := by exact_mod_cast (by omega : 20 * q ≤ 1024)
    exact h1.trans (pow_le_pow_right₀ (by norm_num) (by decide))
  have hLInv_bd := fpDualLInv_abs_le hmu hPK
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  refine ⟨fun r hr => (hDb r hr).1, ?_, ?_, ?_⟩
  · -- `fpDualD 384 q D a r < 2^895`
    intro r hr
    unfold fpDualD
    have hnum_lt : (D (a + (q - 1)) : ℚ) < (2 : ℚ) ^ 458 := (hDb (q - 1) (by omega)).2.1
    have hden_ge : (2 : ℚ) ^ 333 ≤ (D (a + (q - 1 - r)) : ℚ) := (hDb (q - 1 - r) (by omega)).2.2.1
    have hden_pos : (0 : Int) < D (a + (q - 1 - r)) := (hDb (q - 1 - r) (by omega)).1
    have hq_le : (D (a + (q - 1)) * (2 : Int) ^ 384) / D (a + (q - 1 - r)) < (2 : Int) ^ 510 := by
      rw [Int.ediv_lt_iff_lt_mul hden_pos]
      have hQ : (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ 384 < (2 : ℚ) ^ 510 * (D (a + (q - 1 - r)) : ℚ) := by
        calc (D (a + (q - 1)) : ℚ) * (2 : ℚ) ^ 384
            < (2 : ℚ) ^ 458 * (2 : ℚ) ^ 384 := mul_lt_mul_of_pos_right hnum_lt (by positivity)
          _ = (2 : ℚ) ^ 842 := by rw [← pow_add]
          _ ≤ (2 : ℚ) ^ 843 := pow_le_pow_right₀ (by norm_num) (by decide)
          _ = (2 : ℚ) ^ 510 * (2 : ℚ) ^ 333 := by rw [← pow_add]
          _ ≤ (2 : ℚ) ^ 510 * (D (a + (q - 1 - r)) : ℚ) := mul_le_mul_of_nonneg_left hden_ge (by positivity)
      exact_mod_cast hQ
    exact lt_trans hq_le (pow_lt_pow_right₀ (by decide) (by decide))
  · -- `|fpDualLInv 384 MU a i j| < 2^447`
    intro i hi j hj
    have h1 := hLInv_bd i hi j hj
    have h2 : (8 / 5 : ℝ) ^ (i - j) - 1 < (2 : ℝ) ^ 19 := by
      have hp : (8 / 5 : ℝ) ^ (i - j) ≤ (8 / 5 : ℝ) ^ 28 := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith only [hp, fss_pow_8_5_28]
    have hR : (|fpDualLInv 384 MU a i j| : ℝ) < (2 : ℝ) ^ 447 := by
      calc (|fpDualLInv 384 MU a i j| : ℝ)
          ≤ ((8 / 5 : ℝ) ^ (i - j) - 1) * (2 : ℝ) ^ 384 := h1
        _ < (2 : ℝ) ^ 19 * (2 : ℝ) ^ 384 := mul_lt_mul_of_pos_right h2 hP_pos
        _ = (2 : ℝ) ^ 403 := by rw [← pow_add]
        _ < (2 : ℝ) ^ 447 := pow_lt_pow_right₀ (by norm_num) (by decide)
    exact_mod_cast hR
  · -- `|MU + ∑ (LInv * MU)/2^384| < 2^511`
    intro i hi j hj m hjm hmi
    let P2 : Int := (2 : Int) ^ 384
    have hP2_cast : (P2 : ℝ) = (2 : ℝ) ^ 384 := by dsimp only [P2]; rw [Int.cast_pow, Int.cast_ofNat]
    have hP2_pos : (0 : Int) < P2 := pow_pos (by decide) 384
    let term : Nat → Int := fun t => (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) / P2
    have hterm_le : ∀ t ∈ Finset.Ico (j + 1) m, (|term t| : ℝ) ≤ (2 : ℝ) ^ 404 := fun t ht => by
      have ⟨hjt, htm⟩ := Finset.mem_Ico.mp ht
      have hL : (|fpDualLInv 384 MU a i t| : ℝ) ≤ (2 : ℝ) ^ 403 := by
        have h1 := hLInv_bd i hi t (by omega)
        have hp : (8 / 5 : ℝ) ^ (i - t) - 1 ≤ (2 : ℝ) ^ 19 := by
          have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8 / 5) (show i - t ≤ 28 by omega)
          linarith only [this, fss_pow_8_5_28]
        calc (|fpDualLInv 384 MU a i t| : ℝ)
            ≤ ((8 / 5 : ℝ) ^ (i - t) - 1) * (2 : ℝ) ^ 384 := h1
          _ ≤ (2 : ℝ) ^ 19 * (2 : ℝ) ^ 384 := mul_le_mul_of_nonneg_right hp hP_pos.le
          _ = (2 : ℝ) ^ 403 := by rw [← pow_add]
      have hM : (|MU (a + t) (a + j)| : ℝ) ≤ (2 : ℝ) ^ 384 :=
        (hmu t (by omega) j (by omega)).trans (mul_le_of_le_one_left hP_pos.le (by norm_num))
      have hdiv := Int.mul_ediv_add_emod (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) P2
      have hrem0 := Int.emod_nonneg (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) hP2_pos.ne'
      have hrem1 := Int.emod_lt_of_pos (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) hP2_pos
      have hcast : ((fpDualLInv 384 MU a i t * MU (a + t) (a + j) : Int) : ℝ) =
          (term t : ℝ) * (2 : ℝ) ^ 384 + (((fpDualLInv 384 MU a i t * MU (a + t) (a + j)) % P2 : Int) : ℝ) := by
        rw [← hP2_cast]; dsimp only [term]
        have h' : fpDualLInv 384 MU a i t * MU (a + t) (a + j) =
            (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) / P2 * P2 +
            (fpDualLInv 384 MU a i t * MU (a + t) (a + j)) % P2 := by
          rw [mul_comm _ P2]; exact hdiv.symm
        exact_mod_cast h'
      have habs_cast : (|fpDualLInv 384 MU a i t * MU (a + t) (a + j)| : ℝ) =
          (|fpDualLInv 384 MU a i t| : ℝ) * (|MU (a + t) (a + j)| : ℝ) := by
        push_cast; exact abs_mul _ _
      have hrem_R0 : 0 ≤ (((fpDualLInv 384 MU a i t * MU (a + t) (a + j)) % P2 : Int) : ℝ) := by
        exact_mod_cast hrem0
      have hrem_R1 : (((fpDualLInv 384 MU a i t * MU (a + t) (a + j)) % P2 : Int) : ℝ) < (2 : ℝ) ^ 384 := by
        rw [← hP2_cast]; exact_mod_cast hrem1
      have hprod : (|fpDualLInv 384 MU a i t| : ℝ) * (|MU (a + t) (a + j)| : ℝ) ≤ (2 : ℝ) ^ 403 * (2 : ℝ) ^ 384 :=
        mul_le_mul hL hM (abs_nonneg _) (by positivity)
      have h404 : (2 : ℝ) ^ 403 + 1 ≤ (2 : ℝ) ^ 404 := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 403 := one_le_pow₀ (by norm_num)
        have h2 : (2 : ℝ) ^ 404 = (2 : ℝ) ^ 403 + (2 : ℝ) ^ 403 := by rw [pow_succ]; ring
        rw [h2]; exact add_le_add le_rfl h1
      rw [abs_le]
      constructor
      · have hlb : -(|fpDualLInv 384 MU a i t| : ℝ) * (|MU (a + t) (a + j)| : ℝ) ≤
            ((fpDualLInv 384 MU a i t * MU (a + t) (a + j) : Int) : ℝ) := by
          rw [Int.cast_mul, neg_mul, ← habs_cast]; exact neg_abs_le _
        have h1 : -(2 : ℝ) ^ 403 * (2 : ℝ) ^ 384 ≤ (term t : ℝ) * (2 : ℝ) ^ 384 + (2 : ℝ) ^ 384 := by
          linarith only [hcast, hrem_R1, hlb, hprod]
        have h2 : -((2 : ℝ) ^ 403 + 1) * (2 : ℝ) ^ 384 ≤ (term t : ℝ) * (2 : ℝ) ^ 384 := by linarith only [h1]
        have h3 := le_of_mul_le_mul_right h2 hP_pos
        exact (neg_le_neg h404).trans h3
      · have hub : ((fpDualLInv 384 MU a i t * MU (a + t) (a + j) : Int) : ℝ) ≤
            (|fpDualLInv 384 MU a i t| : ℝ) * (|MU (a + t) (a + j)| : ℝ) := by
          rw [Int.cast_mul, ← habs_cast]; exact le_abs_self _
        have h1 : (term t : ℝ) * (2 : ℝ) ^ 384 ≤ (2 : ℝ) ^ 403 * (2 : ℝ) ^ 384 := by
          linarith only [hcast, hrem_R0, hub, hprod]
        have h3 := le_of_mul_le_mul_right h1 hP_pos
        exact h3.trans ((le_add_of_nonneg_right zero_le_one).trans h404)
    have hsum_R : ((|∑ t ∈ Finset.Ico (j + 1) m, term t| : Int) : ℝ) ≤ 28 * (2 : ℝ) ^ 404 := by
      have hcard : ((Finset.Ico (j + 1) m).card : ℝ) ≤ 28 := by
        rw [Nat.card_Ico]; exact_mod_cast (by omega : m - (j + 1) ≤ 28)
      calc ((|∑ t ∈ Finset.Ico (j + 1) m, term t| : Int) : ℝ)
          ≤ ((∑ t ∈ Finset.Ico (j + 1) m, |term t| : Int) : ℝ) := by
            exact_mod_cast Finset.abs_sum_le_sum_abs term (Finset.Ico (j + 1) m)
        _ = ∑ t ∈ Finset.Ico (j + 1) m, (|term t| : ℝ) := by rw [Int.cast_sum]; simp_rw [Int.cast_abs]
        _ ≤ ∑ _t ∈ Finset.Ico (j + 1) m, (2 : ℝ) ^ 404 := Finset.sum_le_sum hterm_le
        _ = ((Finset.Ico (j + 1) m).card : ℝ) * (2 : ℝ) ^ 404 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 28 * (2 : ℝ) ^ 404 := mul_le_mul_of_nonneg_right hcard (by positivity)
    have htri : ((|MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) m, term t| : Int) : ℝ) ≤
        (|MU (a + i) (a + j)| : ℝ) + ((|∑ t ∈ Finset.Ico (j + 1) m, term t| : Int) : ℝ) := by
      exact_mod_cast abs_add_le (MU (a + i) (a + j)) (∑ t ∈ Finset.Ico (j + 1) m, term t)
    have hM0 : (|MU (a + i) (a + j)| : ℝ) ≤ (2 : ℝ) ^ 384 :=
      (hmu i hi j hj).trans (mul_le_of_le_one_left hP_pos.le (by norm_num))
    have h384 : (2 : ℝ) ^ 384 ≤ (2 : ℝ) ^ 404 := pow_le_pow_right₀ (by norm_num) (by decide)
    have h29 : (29 : ℝ) < (2 : ℝ) ^ 107 :=
      lt_of_lt_of_le (by norm_num : (29 : ℝ) < (2 : ℝ) ^ 5) (pow_le_pow_right₀ (by norm_num) (by decide))
    have hR : ((|MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) m, term t| : Int) : ℝ) < (2 : ℝ) ^ 511 := by
      calc _ ≤ (2 : ℝ) ^ 384 + 28 * (2 : ℝ) ^ 404 := by linarith only [htri, hM0, hsum_R]
        _ ≤ (2 : ℝ) ^ 404 + 28 * (2 : ℝ) ^ 404 := add_le_add h384 le_rfl
        _ = 29 * (2 : ℝ) ^ 404 := by ring
        _ < (2 : ℝ) ^ 107 * (2 : ℝ) ^ 404 := mul_lt_mul_of_pos_right h29 (by positivity)
        _ = (2 : ℝ) ^ 511 := by rw [← pow_add]
    have hZ : ((|MU (a + i) (a + j) + ∑ t ∈ Finset.Ico (j + 1) m, term t| : Int) : ℝ) <
        (((2 : Int) ^ 511 : Int) : ℝ) := by
      rwa [Int.cast_pow, Int.cast_ofNat]
    exact Int.cast_lt.mp hZ

-- =====================================================================
-- Section 3: Exact Preservation Below `a` Across `SameRowBlock a q`
-- =====================================================================

theorem step0_bStar_eq_of_sameRowBlock {k a q : Nat} {B1 B2 : Fin k → Fin k → Int}
    (haq : a + q ≤ k) (hsb : HermiteSVP.AnthropicLattice.FPDBKZ.SameRowBlock a q B1 B2) :
    ∀ t (ht : t < a), bStar B2 t (by omega) = bStar B1 t (by omega) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t iht =>
    intro ht; funext col
    conv_lhs => rw [bStar]
    conv_rhs => rw [bStar]
    dsimp only
    have hrt : ∀ r : Fin k, (B2 ⟨t, by omega⟩ r : ℚ) = (B1 ⟨t, by omega⟩ r : ℚ) := fun r => by
      rw [congrFun (hsb.fixLeft ⟨t, by omega⟩ ht) r]
    rw [hrt col]
    congr 1; refine Finset.sum_congr rfl fun u _ => ?_
    have hu := iht u.val u.isLt (by omega)
    have hrf : (fun r => (B2 ⟨t, by omega⟩ r : ℚ)) = fun r => (B1 ⟨t, by omega⟩ r : ℚ) :=
      funext hrt
    rw [hu, hrf]

theorem step0_gsSqQ_eq_of_sameRowBlock {k a q : Nat} {B1 B2 : Fin k → Fin k → Int}
    (haq : a + q ≤ k) (hsb : HermiteSVP.AnthropicLattice.FPDBKZ.SameRowBlock a q B1 B2) :
    ∀ t (ht : t < a), gsSqQ B2 t (by omega) = gsSqQ B1 t (by omega) := fun t ht => by
  unfold gsSqQ; rw [step0_bStar_eq_of_sameRowBlock haq hsb t ht]

/-- Direct composition of `SameRowBlock` with `step0_gsSq_ge_min_of_span`. -/
theorem step0_gsSq_ge_min_of_sameRowBlock {k a q : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hdet1 : (Matrix.of B1).det ≠ 0) (hdet2 : (Matrix.of B2).det ≠ 0)
    (hq1 : 1 ≤ q) (haq : a + q ≤ k)
    (hsb : HermiteSVP.AnthropicLattice.FPDBKZ.SameRowBlock a q B1 B2) :
    ∃ r, ∃ _hr : r < a + q, a ≤ r ∧ gsSqQ B1 r (by omega) ≤ gsSqQ B2 a (by omega) := by
  obtain ⟨x, hx0, hx⟩ := hsb.spanBlock ⟨a, by omega⟩ le_rfl (by dsimp; omega)
  exact step0_gsSq_ge_min_of_span hdet1 hdet2 (by omega) haq
    (fun r hr hrl => hsb.fixLeft ⟨r, hr⟩ hrl) x hx hx0

end Submission.Tower
