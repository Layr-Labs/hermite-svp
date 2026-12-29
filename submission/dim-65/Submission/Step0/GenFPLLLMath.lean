import Submission.Step0Base.FPCholeskyMath

/-!
# Unified Shifted & Gap-Weighted Fixed-Point Cholesky LLL Math (`GenFPLLLMath`)

Generalizes `Step0Base.FPCholeskyMath` in ONE clean pure-`ℚ`/`ℤ` framework covering ALL calls
to `fpLLLRangeCode` across both Step 0 and Step 1:
1. **Gram right-shift `sh2` (`0 ≤ sh2 ≤ 384`):**
   - Step 0 (`sh2 = 0`): `gsSqS B j hj 0 = gsSqQ B j hj`.
   - Step 1 (`sh2 = 2 * s_p ≤ 278`): `p · B_0` superlattice LLL (`gsSqS B j hj sh2 = gsSqQ B j hj / 2^sh2`)
     with full `P = 384`-bit fractional Cholesky accuracy whenever `2^sh2 ≤ gsSqQ B 0`!
2. **Monotone gap weight `G : Nat → ℚ` (`1 ≤ G a`, `G a ≤ G (a+1)`):**
   - Full-range LLL (`lo = 0`, Step 0 & Step 1): `G = fun _ => 1`, `G_sqrt = 1` (reduces verbatim
     to `FPCholeskyInv` at `sh2 = 0`).
   - Frozen-prefix range LLL (`lo > 0`, `S8` Core-10 / suffix / prefix freezing): absorbs jumps
     across frozen boundaries `[0, lo)` with ZERO compounding!
3. **Exact `srLoopFn` & `SRLoopFit` connection** (including `psi mod p` tracking for Step 1) and
   exact integer swap-count potential bound from `lllPhi`.

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Submission.Step0

open scoped BigOperators
open HermiteSVP.Gen HermiteSVP.FP

-- =====================================================================
-- Section 1: Shifted GSO Quantities & `FPCholeskyInvGen`
-- =====================================================================

/-- Shifted GSO squared norm `gsSqS B j hj sh2 = gsSqQ B j hj / 2^sh2`. -/
noncomputable def gsSqS {k : Nat} (B : Fin k → Fin k → Int) (j : Nat) (hj : j < k) (sh2 : Nat) : ℚ :=
  gsSqQ B j hj / (2 : ℚ) ^ sh2

/-- Shifted GSO projection `gsRS B i j hi hj sh2 = gsR B i j hi hj / 2^sh2`. -/
noncomputable def gsRS {k : Nat} (B : Fin k → Fin k → Int) (i j : Nat) (hi : i < k) (hj : j < k) (sh2 : Nat) : ℚ :=
  gsR B i j hi hj / (2 : ℚ) ^ sh2

/-- Shifted row squared norm `rowSqS B i hi sh2 = rowSqQ B i hi / 2^sh2`. -/
def rowSqS {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hi : i < k) (sh2 : Nat) : ℚ :=
  rowSqQ B i hi / (2 : ℚ) ^ sh2

theorem gsSqS_zero {k : Nat} (B : Fin k → Fin k → Int) (j : Nat) (hj : j < k) :
    gsSqS B j hj 0 = gsSqQ B j hj := by
  unfold gsSqS; rw [pow_zero, div_one]

theorem gsRS_self {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i : Nat} (hi : i < k) (sh2 : Nat) :
    gsRS B i i hi hi sh2 = gsSqS B i hi sh2 := by
  unfold gsRS gsSqS; rw [gsR_self B hdet hi]

theorem gsRS_eq_mu_mul_gsSqS {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i j : Nat} (hi : i < k) (hj : j < k) (hji : j < i) (sh2 : Nat) :
    gsRS B i j hi hj sh2 = gsMuQ B i j hi hj * gsSqS B j hj sh2 := by
  unfold gsRS gsSqS; rw [gsR_eq_mu_mul_gsSqQ B hdet hi hj hji, mul_div_assoc]

theorem gsRS_eq_cholesky {k : Nat} (B : Fin k → Fin k → Int)
    {i j : Nat} (hi : i < k) (hj : j < k) (sh2 : Nat) :
    gsRS B i j hi hj sh2 = (gramMat B ⟨i, hi⟩ ⟨j, hj⟩ : ℚ) / (2 : ℚ) ^ sh2 -
      ∑ l : Fin j, gsMuQ B j l.val hj (by omega) * gsRS B i l.val hi (by omega) sh2 := by
  unfold gsRS
  rw [gsR_eq_cholesky B hi hj, sub_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun l _ => by rw [mul_div_assoc]

theorem gsRS_sq_le_rowSqS_mul_gsSqS {k : Nat} (B : Fin k → Fin k → Int)
    {i j : Nat} (hi : i < k) (hj : j < k) (sh2 : Nat) :
    (gsRS B i j hi hj sh2) ^ 2 ≤ rowSqS B i hi sh2 * gsSqS B j hj sh2 := by
  unfold gsRS rowSqS gsSqS
  have hpos : (0 : ℚ) < ((2 : ℚ) ^ sh2) ^ 2 := by positivity
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (gsR_sq_le_rowSqQ_mul_gsSqQ B hi hj) hpos.le

theorem gsSqS_pos {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {j : Nat} (hj : j < k) (sh2 : Nat) : 0 < gsSqS B j hj sh2 :=
  div_pos (bStar_props B hdet j hj).2.1 (by positivity)

/-- Unified shifted + gap-weighted static Cholesky invariant on rows `0 .. i - 1`. -/
structure FPCholeskyInvGen {k : Nat} (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int)
    (D : Nat → Int) (i P sh2 : Nat) (alpha : ℚ) (G : Nat → ℚ) : Prop where
  hi : i ≤ k
  hdet : (Matrix.of B).det ≠ 0
  halpha_ge : 1 ≤ alpha
  halpha_le : alpha ≤ 7 / 5
  hG_ge1 : ∀ a, 1 ≤ G a
  hG_mono : ∀ a b, a ≤ b → G a ≤ G b
  hG_big : G k * (8 : ℚ) ^ k * 10000 ≤ (2 : ℚ) ^ P
  hlow0 : (hi0 : 0 < i) → (1 : ℚ) ≤ G 0 * gsSqS B 0 (lt_of_lt_of_le hi0 hi) sh2
  hmu : ∀ a b (ha : a < i) (hb : b < a), |gsMuQ B a b (by omega) (by omega)| ≤ 501 / 1000
  hlov : ∀ a (ha : a + 1 < i),
    gsSqS B a (by omega) sh2 * G a ≤ alpha * gsSqS B (a + 1) (by omega) sh2 * G (a + 1)
  hD_err : ∀ a (ha : a < i),
    |(D a : ℚ) / (2 : ℚ) ^ P - gsSqS B a (by omega) sh2| ≤
      (G a * (8 : ℚ) ^ a / (2 : ℚ) ^ P) * gsSqS B a (by omega) sh2
  hMU_err : ∀ a b (ha : a < i) (hb : b < a),
    |(MU a b : ℚ) / (2 : ℚ) ^ P - gsMuQ B a b (by omega) (by omega)| ≤
      4 * (G b * (8 : ℚ) ^ b / (2 : ℚ) ^ P)

theorem FPCholeskyInvGen.of_fpCholeskyInv {k : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {i P : Nat} {alpha : ℚ}
    (inv : FPCholeskyInv B MU D i P alpha) :
    FPCholeskyInvGen B MU D i P 0 alpha (fun _ => 1) where
  hi := inv.hi
  hdet := inv.hdet
  halpha_ge := inv.halpha_ge
  halpha_le := inv.halpha_le
  hG_ge1 := fun _ => le_rfl
  hG_mono := fun _ _ _ => le_rfl
  hG_big := by simpa only [one_mul] using inv.hP_big
  hlow0 := fun hi0 => by
    rw [one_mul, gsSqS_zero]
    have h1 := fp_gsSqQ_lower inv hi0
    simpa only [pow_zero, one_mul] using h1
  hmu := inv.hmu
  hlov := fun a ha => by
    rw [gsSqS_zero, gsSqS_zero, mul_one, mul_one]; exact inv.hlov a ha
  hD_err := fun a ha => by
    rw [gsSqS_zero, one_mul]; exact inv.hD_err a ha
  hMU_err := fun a b ha hb => by
    rw [one_mul]; exact inv.hMU_err a b ha hb

theorem FPCholeskyInvGen.to_fpCholeskyInv {k : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {i P : Nat} {alpha : ℚ}
    (inv : FPCholeskyInvGen B MU D i P 0 alpha (fun _ => 1)) :
    FPCholeskyInv B MU D i P alpha where
  hi := inv.hi
  hdet := inv.hdet
  halpha_ge := inv.halpha_ge
  halpha_le := inv.halpha_le
  hP_big := by simpa only [one_mul] using inv.hG_big
  hmu := inv.hmu
  hlov := fun a ha => by
    have h := inv.hlov a ha
    simpa only [gsSqS_zero, mul_one] using h
  hD_err := fun a ha => by
    have h := inv.hD_err a ha
    simpa only [gsSqS_zero, one_mul] using h
  hMU_err := fun a b ha hb => by
    have h := inv.hMU_err a b ha hb
    simpa only [one_mul] using h

theorem fp_gen_ratio {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P sh2 : Nat} {alpha : ℚ} {G : Nat → ℚ}
    (inv : FPCholeskyInvGen B MU D i P sh2 alpha G)
    {l j : Nat} (hlj : l ≤ j) (hj : j < i) :
    gsSqS B l (lt_of_le_of_lt hlj (lt_of_lt_of_le hj inv.hi)) sh2 * G l ≤
      alpha ^ (j - l) * (gsSqS B j (lt_of_lt_of_le hj inv.hi) sh2 * G j) := by
  have hik : i ≤ k := inv.hi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlj
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp only [Nat.add_zero, pow_zero, one_mul, le_refl]
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := inv.hlov (l + d) (by omega)
    have ha_nn : (0 : ℚ) ≤ alpha ^ d := pow_nonneg (by linarith [inv.halpha_ge]) d
    calc gsSqS B l (by omega) sh2 * G l
        ≤ alpha ^ d * (gsSqS B (l + d) (by omega) sh2 * G (l + d)) := h1
      _ ≤ alpha ^ d * (alpha * gsSqS B (l + d + 1) (by omega) sh2 * G (l + d + 1)) :=
          mul_le_mul_of_nonneg_left h2 ha_nn
      _ = alpha ^ (d + 1) * (gsSqS B (l + (d + 1)) (by omega) sh2 * G (l + (d + 1))) := by
          rw [pow_succ]; ring

theorem fp_gen_lower {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P sh2 : Nat} {alpha : ℚ} {G : Nat → ℚ}
    (inv : FPCholeskyInvGen B MU D i P sh2 alpha G) {j : Nat} (hj : j < i) :
    (1 : ℚ) ≤ alpha ^ j * (gsSqS B j (lt_of_lt_of_le hj inv.hi) sh2 * G j) := by
  have hik : i ≤ k := inv.hi
  have h0 := inv.hlow0 (by omega)
  have hr := fp_gen_ratio inv (Nat.zero_le j) hj
  rw [Nat.sub_zero] at hr
  linarith [mul_comm (G 0) (gsSqS B 0 (by omega) sh2)]

theorem fp_gen_D_pos {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P sh2 : Nat} {alpha : ℚ} {G : Nat → ℚ}
    (inv : FPCholeskyInvGen B MU D i P sh2 alpha G) {j : Nat} (hj : j < i) :
    (3 / 4 : ℚ) * gsSqS B j (lt_of_lt_of_le hj inv.hi) sh2 ≤ (D j : ℚ) / (2 : ℚ) ^ P ∧ 0 < D j := by
  have hik : i ≤ k := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hgs_pos := gsSqS_pos B inv.hdet (by omega : j < k) sh2
  have hGj : G j ≤ G k := inv.hG_mono j k (by omega)
  have h8 : (8 : ℚ) ^ j ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have heps : G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P ≤ 1 / 4 := by
    rw [div_le_iff₀ hP_pos]
    have hmul : G j * (8 : ℚ) ^ j ≤ G k * (8 : ℚ) ^ k :=
      mul_le_mul hGj h8 (by positivity) (by linarith [inv.hG_ge1 k])
    linarith [inv.hG_big]
  have hlow : (3 / 4 : ℚ) * gsSqS B j (by omega) sh2 ≤ (D j : ℚ) / (2 : ℚ) ^ P := by
    have herr := (abs_le.mp (inv.hD_err j hj)).1
    have hmul : (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 ≤
        (1 / 4 : ℚ) * gsSqS B j (by omega) sh2 := mul_le_mul_of_nonneg_right heps hgs_pos.le
    linarith
  have hD_pos : 0 < D j := by
    have hq : (0 : ℚ) < (D j : ℚ) / (2 : ℚ) ^ P := by linarith
    exact_mod_cast (div_pos_iff_of_pos_right hP_pos).mp hq
  exact ⟨hlow, hD_pos⟩

-- =====================================================================
-- Section 2: Shifted Reduced & Unreduced Cholesky Error Bounds
-- =====================================================================

/-- Exact equality `(gramMat B i j * 2^(P - sh2) : ℚ) / 2^P = gramMat B i j / 2^sh2` for `sh2 ≤ P`. -/
theorem gram_shift_div_pow {P sh2 : Nat} (hsh2 : sh2 ≤ P) (g : Int) :
    ((g * (2 : Int) ^ (P - sh2) : Int) : ℚ) / (2 : ℚ) ^ P = (g : ℚ) / (2 : ℚ) ^ sh2 := by
  push_cast
  have hpow : (2 : ℚ) ^ P = (2 : ℚ) ^ (P - sh2) * (2 : ℚ) ^ sh2 := by
    rw [← pow_add, show P - sh2 + sh2 = P by omega]
  rw [hpow, mul_comm (g : ℚ), mul_div_mul_left _ _ (by positivity)]

/-- Shifted + gap-weighted Cholesky row error for a SIZE-REDUCED row `i` (`∀ l < i, |μ_{i,l}| ≤ 501/1000`). -/
theorem fp_cholesky_reduced_err_gen {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P sh2 : Nat} {alpha : ℚ} {G : Nat → ℚ}
    (inv : FPCholeskyInvGen B MU D i P sh2 alpha G)
    (hi : i < k) (hsh2 : sh2 ≤ P)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 501 / 1000)
    (R_row MU_row : Nat → Int)
    (hR_def : ∀ j (hj : j ≤ i), R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ (P - sh2) -
      ∑ l ∈ Finset.range j, ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ P))
    (hMU_def : ∀ j < i, MU_row j = (R_row j * (2 : Int) ^ P) / D j) :
    (∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2| ≤
        (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤
        4 * (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P)) ∧
    (1 ≤ i → |(R_row i : ℚ) / (2 : ℚ) ^ P - gsSqS B i hi sh2| ≤
      (71 / 100 : ℚ) * (G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2) := by
  have hik : i ≤ k := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hpref : ∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2| ≤
        (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤
        4 * (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have hgs_j := gsSqS_pos B inv.hdet (by omega : j < k) sh2
      have hGj_pos : 0 < G j := by linarith [inv.hG_ge1 j]
      have hR_err : |(R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2| ≤
          (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
        by_cases hj0 : j = 0
        · subst hj0
          have h0 : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ (P - sh2) := by
            have := hR_def 0 (Nat.zero_le i)
            simpa only [Finset.range_zero, Finset.sum_empty, sub_zero] using this
          have hch := gsRS_eq_cholesky B hi (by omega : 0 < k) sh2
          simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
          rw [h0, hch, gram_shift_div_pow hsh2, sub_self, abs_zero]
          positivity
        · have hj1 : 1 ≤ j := by omega
          have hR_j : (R_row j : ℚ) / (2 : ℚ) ^ P =
              (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) / (2 : ℚ) ^ sh2 -
              ∑ l : Fin j, ((((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
            rw [hR_def j (by omega), Int.cast_sub, sub_div, gram_shift_div_pow hsh2,
                Int.cast_sum, Finset.sum_div,
                Fin.sum_univ_eq_sum_range (fun l => (((MU j l * R_row l) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) j]
            congr 1; refine Finset.sum_congr rfl fun l _ => by simp only [hj, ↓reduceIte]
          have hch := gsRS_eq_cholesky B hi (by omega : j < k) sh2
          have hsub : (R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2 =
              ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsRS B i l.val hi (by omega) sh2 -
                (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
            rw [hR_j, hch, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
          rw [hsub]
          have hsum_le : |∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsRS B i l.val hi (by omega) sh2 -
                (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)| ≤
              ∑ l : Fin j, ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) *
                (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
            calc _ ≤ ∑ l : Fin j, |gsMuQ B j l.val (by omega) (by omega) * gsRS B i l.val hi (by omega) sh2 -
                  (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P| :=
                Finset.abs_sum_le_sum_abs _ _
              _ ≤ _ := Finset.sum_le_sum fun l _ => by
                have hlj : l.val < j := l.isLt
                rw [abs_sub_comm]
                have hpt := fp_prod_term_err (MU j l.val) (R_row l.val)
                  (gsMuQ B j l.val (by omega) (by omega)) (gsRS B i l.val hi (by omega) sh2) P
                have hM_err := inv.hMU_err j l.val hj hlj
                have hM_abs : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
                  have hmu_jl := inv.hmu j l.val hj hlj
                  have hGl : G l.val ≤ G k := inv.hG_mono l.val k (by omega)
                  have h8 : (8 : ℚ) ^ l.val ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
                  have hmul : G l.val * (8 : ℚ) ^ l.val ≤ G k * (8 : ℚ) ^ k :=
                    mul_le_mul hGl h8 (by positivity) (by linarith [inv.hG_ge1 k])
                  have hsm : 4 * (G l.val * (8 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
                    rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hG_big]
                  have htri : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤
                      |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| +
                      |gsMuQ B j l.val (by omega) (by omega)| := by
                    have h := abs_add_le ((MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega))
                      (gsMuQ B j l.val (by omega) (by omega))
                    rwa [sub_add_cancel] at h
                  linarith
                have hr_abs : |gsRS B i l.val hi (by omega) sh2| ≤ (501 / 1000 : ℚ) * gsSqS B l.val (by omega) sh2 := by
                  rw [gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) (by omega) sh2, abs_mul,
                    abs_of_pos (gsSqS_pos B inv.hdet (by omega) sh2)]
                  exact mul_le_mul_of_nonneg_right (hmu_i l.val (by omega)) (gsSqS_pos B inv.hdet (by omega) sh2).le
                have hR_l := (ih l.val hlj (by omega)).1
                have hrat := fp_gen_ratio inv hlj.le hj
                have hlow := fp_gen_lower inv hj
                have hGl_nn : 0 ≤ G l.val := by linarith [inv.hG_ge1 l.val]
                have ht1 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| *
                    |gsRS B i l.val hi (by omega) sh2| ≤
                    (2004 / 1000 : ℚ) * ((8 : ℚ) ^ l.val * alpha ^ (j - l.val)) * (G j / (2 : ℚ) ^ P) *
                      gsSqS B j (by omega) sh2 := by
                  calc _ ≤ (4 * (G l.val * (8 : ℚ) ^ l.val / (2 : ℚ) ^ P)) *
                        ((501 / 1000 : ℚ) * gsSqS B l.val (by omega) sh2) :=
                      mul_le_mul hM_err hr_abs (abs_nonneg _) (by positivity)
                    _ = (2004 / 1000 : ℚ) * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P) *
                        (gsSqS B l.val (by omega) sh2 * G l.val) := by ring
                    _ ≤ (2004 / 1000 : ℚ) * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P) *
                        (alpha ^ (j - l.val) * (gsSqS B j (by omega) sh2 * G j)) :=
                      mul_le_mul_of_nonneg_left hrat (by positivity)
                    _ = _ := by ring
                have ht2 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| *
                    |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsRS B i l.val hi (by omega) sh2| ≤
                    (502 / 1000 : ℚ) * ((8 : ℚ) ^ l.val * alpha ^ (j - l.val)) * (G j / (2 : ℚ) ^ P) *
                      gsSqS B j (by omega) sh2 := by
                  calc _ ≤ (502 / 1000 : ℚ) * ((G l.val * (8 : ℚ) ^ l.val / (2 : ℚ) ^ P) *
                        gsSqS B l.val (by omega) sh2) :=
                      mul_le_mul hM_abs hR_l (abs_nonneg _) (by norm_num)
                    _ = (502 / 1000 : ℚ) * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P) *
                        (gsSqS B l.val (by omega) sh2 * G l.val) := by ring
                    _ ≤ (502 / 1000 : ℚ) * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P) *
                        (alpha ^ (j - l.val) * (gsSqS B j (by omega) sh2 * G j)) :=
                      mul_le_mul_of_nonneg_left hrat (by positivity)
                    _ = _ := by ring
                have ht3 : 1 / (2 : ℚ) ^ P ≤ alpha ^ j * (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
                  calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
                    _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ j * (gsSqS B j (by omega) sh2 * G j)) :=
                      mul_le_mul_of_nonneg_left hlow (by positivity)
                    _ = _ := by ring
                linarith [hpt]
          have hgeom := fp_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le j hj1
          have hfact : ∑ l : Fin j, ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val * alpha ^ (j - l.val) + alpha ^ j) *
                (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 =
              ((∑ l ∈ Finset.range j, (2506 / 1000 : ℚ) * (8 : ℚ) ^ l * alpha ^ (j - l)) +
                (j : ℚ) * alpha ^ j) * (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib,
                Fin.sum_univ_eq_sum_range (fun l => (2506 / 1000 : ℚ) * (8 : ℚ) ^ l * alpha ^ (j - l)) j,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hfact] at hsum_le
          have hmul_le : ((∑ l ∈ Finset.range j, (2506 / 1000 : ℚ) * (8 : ℚ) ^ l * alpha ^ (j - l)) +
                (j : ℚ) * alpha ^ j) * (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 ≤
              ((71 / 100 : ℚ) * (8 : ℚ) ^ j) * (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgeom (by positivity)) hgs_j.le
          have h71 : ((71 / 100 : ℚ) * (8 : ℚ) ^ j) * (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 ≤
              (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
            have hrew : ((71 / 100 : ℚ) * (8 : ℚ) ^ j) * (G j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 =
                (71 / 100 : ℚ) * ((G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2) := by ring
            have hnn : (0 : ℚ) ≤ (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by positivity
            rw [hrew]; linarith
          exact hsum_le.trans (hmul_le.trans h71)
      -- Quotient error for MU_row[j]
      have hD_low := (fp_gen_D_pos inv hj).1
      have hquot := fp_quot_err hgs_j hD_low hR_err (inv.hD_err j hj) (M := 501 / 1000) (by
        rw [gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) hj sh2, mul_div_cancel_right₀ _ hgs_j.ne']
        exact hmu_i j hj)
      rw [gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) hj sh2, mul_div_cancel_right₀ _ hgs_j.ne',
          ← hMU_def j hj] at hquot
      have h1_le : (1 : ℚ) ≤ G j * (8 : ℚ) ^ j := by
        calc (1 : ℚ) = 1 * 1 := by ring
          _ ≤ G j * (8 : ℚ) ^ j := mul_le_mul (inv.hG_ge1 j) (one_le_pow₀ (by norm_num)) (by norm_num) (by linarith [inv.hG_ge1 j])
      have hMU_err : |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤
          4 * (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P) := by
        have hstep : (4 / 3 : ℚ) * (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P +
              (501 / 1000 : ℚ) * (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P)) + 1 / (2 : ℚ) ^ P ≤
            4 * (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P) := by
          have h1P : 1 / (2 : ℚ) ^ P ≤ G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P :=
            (div_le_div_iff_of_pos_right hP_pos).mpr h1_le
          have hnn : (0 : ℚ) ≤ G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P := by positivity
          linarith
        exact hquot.trans hstep
      exact ⟨hR_err, hMU_err⟩
  refine ⟨hpref, ?_⟩
  intro hi1
  have hgs_im1 := gsSqS_pos B inv.hdet (by omega : i - 1 < k) sh2
  have hGim1_pos : 0 < G (i - 1) := by linarith [inv.hG_ge1 (i - 1)]
  have hR_i : (R_row i : ℚ) / (2 : ℚ) ^ P =
      (gramMat B ⟨i, hi⟩ ⟨i, hi⟩ : ℚ) / (2 : ℚ) ^ sh2 -
      ∑ l : Fin i, ((((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
    rw [hR_def i le_rfl, Int.cast_sub, sub_div, gram_shift_div_pow hsh2,
        Int.cast_sum, Finset.sum_div,
        Fin.sum_univ_eq_sum_range (fun l => (((MU_row l * R_row l) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) i]
    congr 1; refine Finset.sum_congr rfl fun l _ => by simp only [lt_irrefl, ↓reduceIte]
  have hch : gsSqS B i hi sh2 = (gramMat B ⟨i, hi⟩ ⟨i, hi⟩ : ℚ) / (2 : ℚ) ^ sh2 -
      ∑ l : Fin i, gsMuQ B i l.val hi (by omega) * gsRS B i l.val hi (by omega) sh2 := by
    rw [← gsRS_self B inv.hdet hi sh2]; exact gsRS_eq_cholesky B hi hi sh2
  have hsub : (R_row i : ℚ) / (2 : ℚ) ^ P - gsSqS B i hi sh2 =
      ∑ l : Fin i, (gsMuQ B i l.val hi (by omega) * gsRS B i l.val hi (by omega) sh2 -
        (((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
    rw [hR_i, hch, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  rw [hsub]
  have hsum_le : |∑ l : Fin i, (gsMuQ B i l.val hi (by omega) * gsRS B i l.val hi (by omega) sh2 -
        (((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)| ≤
      ∑ l : Fin i, ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) *
        (G (i - 1) / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 := by
    calc _ ≤ ∑ l : Fin i, |gsMuQ B i l.val hi (by omega) * gsRS B i l.val hi (by omega) sh2 -
          (((MU_row l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := Finset.sum_le_sum fun l _ => by
        have hli : l.val < i := l.isLt
        rw [abs_sub_comm]
        have hpt := fp_prod_term_err (MU_row l.val) (R_row l.val)
          (gsMuQ B i l.val hi (by omega)) (gsRS B i l.val hi (by omega) sh2) P
        have ⟨hR_l, hM_l⟩ := hpref l.val hli
        have hM_abs : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
          have hGl : G l.val ≤ G k := inv.hG_mono l.val k (by omega)
          have h8 : (8 : ℚ) ^ l.val ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          have hmul : G l.val * (8 : ℚ) ^ l.val ≤ G k * (8 : ℚ) ^ k :=
            mul_le_mul hGl h8 (by positivity) (by linarith [inv.hG_ge1 k])
          have hsm : 4 * (G l.val * (8 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
            rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hG_big]
          have htri : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| ≤
              |(MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega)| +
              |gsMuQ B i l.val hi (by omega)| := by
            have h := abs_add_le ((MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega))
              (gsMuQ B i l.val hi (by omega))
            rwa [sub_add_cancel] at h
          linarith [hmu_i l.val hli]
        have hr_abs : |gsRS B i l.val hi (by omega) sh2| ≤ (501 / 1000 : ℚ) * gsSqS B l.val (by omega) sh2 := by
          rw [gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) hli sh2, abs_mul,
            abs_of_pos (gsSqS_pos B inv.hdet (by omega) sh2)]
          exact mul_le_mul_of_nonneg_right (hmu_i l.val hli) (gsSqS_pos B inv.hdet (by omega) sh2).le
        have hrat0 := fp_gen_ratio inv (by omega : l.val ≤ i - 1) (by omega : i - 1 < i)
        have ha_pow : alpha ^ (i - 1 - l.val) ≤ alpha ^ (i - l.val) :=
          pow_le_pow_right₀ inv.halpha_ge (by omega)
        have hrat : gsSqS B l.val (by omega) sh2 * G l.val ≤
            alpha ^ (i - l.val) * (gsSqS B (i - 1) (by omega) sh2 * G (i - 1)) :=
          hrat0.trans (mul_le_mul_of_nonneg_right ha_pow (by positivity))
        have hlow0 := fp_gen_lower inv (by omega : i - 1 < i)
        have hlow : (1 : ℚ) ≤ alpha ^ i * (gsSqS B (i - 1) (by omega) sh2 * G (i - 1)) :=
          hlow0.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ inv.halpha_ge (by omega)) (by positivity))
        have hGl_nn : 0 ≤ G l.val := by linarith [inv.hG_ge1 l.val]
        have ht1 : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B i l.val hi (by omega)| *
            |gsRS B i l.val hi (by omega) sh2| ≤
            (2004 / 1000 : ℚ) * ((8 : ℚ) ^ l.val * alpha ^ (i - l.val)) * (G (i - 1) / (2 : ℚ) ^ P) *
              gsSqS B (i - 1) (by omega) sh2 := by
          calc _ ≤ (4 * (G l.val * (8 : ℚ) ^ l.val / (2 : ℚ) ^ P)) *
                ((501 / 1000 : ℚ) * gsSqS B l.val (by omega) sh2) :=
              mul_le_mul hM_l hr_abs (abs_nonneg _) (by positivity)
            _ = (2004 / 1000 : ℚ) * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P) *
                (gsSqS B l.val (by omega) sh2 * G l.val) := by ring
            _ ≤ (2004 / 1000 : ℚ) * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P) *
                (alpha ^ (i - l.val) * (gsSqS B (i - 1) (by omega) sh2 * G (i - 1))) :=
              mul_le_mul_of_nonneg_left hrat (by positivity)
            _ = _ := by ring
        have ht2 : |(MU_row l.val : ℚ) / (2 : ℚ) ^ P| *
            |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsRS B i l.val hi (by omega) sh2| ≤
            (502 / 1000 : ℚ) * ((8 : ℚ) ^ l.val * alpha ^ (i - l.val)) * (G (i - 1) / (2 : ℚ) ^ P) *
              gsSqS B (i - 1) (by omega) sh2 := by
          calc _ ≤ (502 / 1000 : ℚ) * ((G l.val * (8 : ℚ) ^ l.val / (2 : ℚ) ^ P) *
                gsSqS B l.val (by omega) sh2) :=
              mul_le_mul hM_abs hR_l (abs_nonneg _) (by norm_num)
            _ = (502 / 1000 : ℚ) * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P) *
                (gsSqS B l.val (by omega) sh2 * G l.val) := by ring
            _ ≤ (502 / 1000 : ℚ) * ((8 : ℚ) ^ l.val / (2 : ℚ) ^ P) *
                (alpha ^ (i - l.val) * (gsSqS B (i - 1) (by omega) sh2 * G (i - 1))) :=
              mul_le_mul_of_nonneg_left hrat (by positivity)
            _ = _ := by ring
        have ht3 : 1 / (2 : ℚ) ^ P ≤ alpha ^ i * (G (i - 1) / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 := by
          calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
            _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ i * (gsSqS B (i - 1) (by omega) sh2 * G (i - 1))) :=
              mul_le_mul_of_nonneg_left hlow (by positivity)
            _ = _ := by ring
        linarith [hpt]
  have hgeom := fp_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le i hi1
  have hfact : ∑ l : Fin i, ((2506 / 1000 : ℚ) * (8 : ℚ) ^ l.val * alpha ^ (i - l.val) + alpha ^ i) *
        (G (i - 1) / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 =
      ((∑ l ∈ Finset.range i, (2506 / 1000 : ℚ) * (8 : ℚ) ^ l * alpha ^ (i - l)) +
        (i : ℚ) * alpha ^ i) * (G (i - 1) / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib,
        Fin.sum_univ_eq_sum_range (fun l => (2506 / 1000 : ℚ) * (8 : ℚ) ^ l * alpha ^ (i - l)) i,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hfact] at hsum_le
  calc _ ≤ ((∑ l ∈ Finset.range i, (2506 / 1000 : ℚ) * (8 : ℚ) ^ l * alpha ^ (i - l)) +
        (i : ℚ) * alpha ^ i) * (G (i - 1) / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 := hsum_le
    _ ≤ ((71 / 100 : ℚ) * (8 : ℚ) ^ i) * (G (i - 1) / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgeom (by positivity)) hgs_im1.le
    _ = (71 / 100 : ℚ) * (G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 := by ring

/-- Shifted Lovász test soundness (`delta_den = 100, delta_num = 99` or arbitrary rational `delta`). -/
theorem fp_lovasz_sound_gen {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P sh2 : Nat} {alpha : ℚ} {G : Nat → ℚ}
    (inv : FPCholeskyInvGen B MU D i P sh2 alpha G)
    (hi1 : 1 ≤ i) (hi : i < k)
    (hG_eq : G i = G (i - 1))
    {R_i MU_im1 : Int}
    (hmu_im1 : |gsMuQ B i (i - 1) hi (by omega)| ≤ 501 / 1000)
    (hRi_err : |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqS B i hi sh2| ≤
      (71 / 100 : ℚ) * (G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2)
    (hMU_err : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤
      4 * (G (i - 1) * (8 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P))
    {delta_num delta_den : Int} (hden : 0 < delta_den) (hnum_le : delta_num ≤ delta_den)
    (halpha_def : (delta_num : ℚ) / (delta_den : ℚ) - 1 / 1000 - (501 / 1000 : ℚ) ^ 2 ≥ 1 / alpha) :
    let t1 : Int := (MU_im1 * MU_im1) / ((2 : Int) ^ P)
    let mu2_d : Int := (t1 * D (i - 1)) / ((2 : Int) ^ P)
    (delta_den * (R_i + mu2_d) < delta_num * D (i - 1) →
      gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
        ((delta_num : ℚ) / (delta_den : ℚ) + 1 / 1000) * gsSqQ B (i - 1) (by omega)) ∧
    (delta_num * D (i - 1) ≤ delta_den * (R_i + mu2_d) →
      gsSqS B (i - 1) (by omega) sh2 * G (i - 1) ≤ alpha * gsSqS B i hi sh2 * G i ∧
      |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqS B i hi sh2| ≤ (G i * (8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqS B i hi sh2) := by
  intro t1 mu2_d
  have ht1_def : t1 = (MU_im1 * MU_im1) / ((2 : Int) ^ P) := rfl
  have hmu2d_def : mu2_d = (t1 * D (i - 1)) / ((2 : Int) ^ P) := rfl
  clear_value t1 mu2_d
  have hik : i ≤ k := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hdenQ : (0 : ℚ) < (delta_den : ℚ) := by exact_mod_cast hden
  have hgs_im1 := gsSqS_pos B inv.hdet (by omega : i - 1 < k) sh2
  have hGim1_pos : 0 < G (i - 1) := by linarith [inv.hG_ge1 (i - 1)]
  have hD_err := inv.hD_err (i - 1) (by omega)
  have hGim1_le : G (i - 1) ≤ G k := inv.hG_mono (i - 1) k (by omega)
  have h8i : (8 : ℚ) ^ i ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have h8im1 : (8 : ℚ) ^ (i - 1) ≤ (8 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
  have heps : G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ P ≤ 1 / 10000 := by
    rw [div_le_iff₀ hP_pos]
    have hmul : G (i - 1) * (8 : ℚ) ^ i ≤ G k * (8 : ℚ) ^ k :=
      mul_le_mul hGim1_le h8i (by positivity) (by linarith [inv.hG_ge1 k])
    linarith [inv.hG_big]
  have h1P : 1 / (2 : ℚ) ^ P ≤ 1 / 10000 := by
    have h1 : (1 : ℚ) ≤ G (i - 1) * (8 : ℚ) ^ i := by
      simpa only [one_mul] using mul_le_mul (inv.hG_ge1 (i - 1)) (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 8)) (by norm_num) hGim1_pos.le
    exact ((div_le_div_iff_of_pos_right hP_pos).mpr h1).trans heps
  have hlow_im1 := fp_gen_lower inv (by omega : i - 1 < i)
  have ha_pow : alpha ^ (i - 1) ≤ (8 : ℚ) ^ i :=
    (pow_le_pow_left₀ (by linarith [inv.halpha_ge]) (by linarith [inv.halpha_le] : alpha ≤ 8) _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have h1_le_d : 1 / (2 : ℚ) ^ P ≤ (1 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2 := by
    calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 := by ring
      _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ (i - 1) * (gsSqS B (i - 1) (by omega) sh2 * G (i - 1))) :=
          mul_le_mul_of_nonneg_left hlow_im1 (by positivity)
      _ = (G (i - 1) * alpha ^ (i - 1) / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 := by ring
      _ ≤ (G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 :=
          mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hP_pos).mpr
            (mul_le_mul_of_nonneg_left ha_pow hGim1_pos.le)) hgs_im1.le
      _ ≤ (1 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2 := mul_le_mul_of_nonneg_right heps hgs_im1.le
  have hMU_sm : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤ 4 / 10000 := by
    have : G (i - 1) * (8 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P ≤ 1 / 10000 :=
      ((div_le_div_iff_of_pos_right hP_pos).mpr (mul_le_mul_of_nonneg_left h8im1 hGim1_pos.le)).trans heps
    linarith [hMU_err]
  have hmu_abs : |(MU_im1 : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
    have htri : |(MU_im1 : ℚ) / (2 : ℚ) ^ P| ≤
        |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| +
        |gsMuQ B i (i - 1) hi (by omega)| := by
      have h := abs_add_le ((MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega))
        (gsMuQ B i (i - 1) hi (by omega))
      rwa [sub_add_cancel] at h
    linarith
  have ht1_err : |(t1 : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2| ≤ 6 / 10000 := by
    rw [ht1_def, sq (gsMuQ B i (i - 1) hi (by omega))]
    have hpt := fp_prod_term_err MU_im1 MU_im1 (gsMuQ B i (i - 1) hi (by omega)) (gsMuQ B i (i - 1) hi (by omega)) P
    dsimp only at hpt
    have h1 : |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| *
        |gsMuQ B i (i - 1) hi (by omega)| ≤ (4 / 10000 : ℚ) * (501 / 1000) :=
      mul_le_mul hMU_sm hmu_im1 (abs_nonneg _) (by norm_num)
    have h2 : |(MU_im1 : ℚ) / (2 : ℚ) ^ P| *
        |(MU_im1 : ℚ) / (2 : ℚ) ^ P - gsMuQ B i (i - 1) hi (by omega)| ≤ (502 / 1000 : ℚ) * (4 / 10000) :=
      mul_le_mul hmu_abs hMU_sm (abs_nonneg _) (by norm_num)
    linarith [hpt, h1, h2, h1P]
  have ht1_abs : |(t1 : ℚ) / (2 : ℚ) ^ P| ≤ 26 / 100 := by
    have hsq : (gsMuQ B i (i - 1) hi (by omega)) ^ 2 ≤ (501 / 1000 : ℚ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hmu_im1 2
    have htri := abs_le.mp ht1_err
    rw [abs_le]; constructor <;> linarith [sq_nonneg (gsMuQ B i (i - 1) hi (by omega))]
  have hmu2d_err : |(mu2_d : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqS B (i - 1) (by omega) sh2| ≤
      (8 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2 := by
    rw [hmu2d_def]
    have hpt := fp_prod_term_err t1 (D (i - 1)) ((gsMuQ B i (i - 1) hi (by omega)) ^ 2)
      (gsSqS B (i - 1) (by omega) sh2) P
    have h1 : |(t1 : ℚ) / (2 : ℚ) ^ P - (gsMuQ B i (i - 1) hi (by omega)) ^ 2| *
        |gsSqS B (i - 1) (by omega) sh2| ≤ (6 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2 := by
      rw [abs_of_pos hgs_im1]; exact mul_le_mul_of_nonneg_right ht1_err hgs_im1.le
    have hD_sm : |(D (i - 1) : ℚ) / (2 : ℚ) ^ P - gsSqS B (i - 1) (by omega) sh2| ≤
        (1 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2 := by
      have : G (i - 1) * (8 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P ≤ 1 / 10000 :=
        ((div_le_div_iff_of_pos_right hP_pos).mpr (mul_le_mul_of_nonneg_left h8im1 hGim1_pos.le)).trans heps
      exact hD_err.trans (mul_le_mul_of_nonneg_right this hgs_im1.le)
    have h2 : |(t1 : ℚ) / (2 : ℚ) ^ P| * |(D (i - 1) : ℚ) / (2 : ℚ) ^ P - gsSqS B (i - 1) (by omega) sh2| ≤
        (26 / 100 : ℚ) * ((1 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2) :=
      mul_le_mul ht1_abs hD_sm (abs_nonneg _) (by norm_num)
    linarith [hpt, h1, h2, h1_le_d]
  have hRi_sm : |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqS B i hi sh2| ≤
      (1 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2 := by
    have : (71 / 100 : ℚ) * (G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ P) ≤ 1 / 10000 := by linarith
    exact hRi_err.trans (mul_le_mul_of_nonneg_right this hgs_im1.le)
  have hD_sm : |(D (i - 1) : ℚ) / (2 : ℚ) ^ P - gsSqS B (i - 1) (by omega) sh2| ≤
      (1 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2 := by
    have : G (i - 1) * (8 : ℚ) ^ (i - 1) / (2 : ℚ) ^ P ≤ 1 / 10000 :=
      ((div_le_div_iff_of_pos_right hP_pos).mpr (mul_le_mul_of_nonneg_left h8im1 hGim1_pos.le)).trans heps
    exact hD_err.trans (mul_le_mul_of_nonneg_right this hgs_im1.le)
  have hdel_le : (delta_num : ℚ) / (delta_den : ℚ) ≤ 1 := by
    rw [div_le_one hdenQ]; exact_mod_cast hnum_le
  constructor
  · intro hlt
    have hltQ : ((R_i : ℚ) / (2 : ℚ) ^ P + (mu2_d : ℚ) / (2 : ℚ) ^ P) <
        ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by
      have h1 : (delta_den : ℚ) * ((R_i : ℚ) + (mu2_d : ℚ)) < (delta_num : ℚ) * (D (i - 1) : ℚ) := by
        exact_mod_cast hlt
      have h2 : (delta_den : ℚ) * ((R_i : ℚ) / (2 : ℚ) ^ P + (mu2_d : ℚ) / (2 : ℚ) ^ P) <
          (delta_num : ℚ) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by
        have hL : (delta_den : ℚ) * ((R_i : ℚ) / (2 : ℚ) ^ P + (mu2_d : ℚ) / (2 : ℚ) ^ P) =
            ((delta_den : ℚ) * ((R_i : ℚ) + (mu2_d : ℚ))) / (2 : ℚ) ^ P := by ring
        have hR : (delta_num : ℚ) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) =
            ((delta_num : ℚ) * (D (i - 1) : ℚ)) / (2 : ℚ) ^ P := by ring
        rw [hL, hR]; exact (div_lt_div_iff_of_pos_right hP_pos).mpr h1
      have h3 := (div_lt_div_iff_of_pos_right hdenQ).mpr h2
      have hL : (delta_den : ℚ) * ((R_i : ℚ) / (2 : ℚ) ^ P + (mu2_d : ℚ) / (2 : ℚ) ^ P) / (delta_den : ℚ) =
          (R_i : ℚ) / (2 : ℚ) ^ P + (mu2_d : ℚ) / (2 : ℚ) ^ P := mul_div_cancel_left₀ _ hdenQ.ne'
      have hR : (delta_num : ℚ) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) / (delta_den : ℚ) =
          ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by ring
      rwa [hL, hR] at h3
    have hD_up : ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) ≤
        ((delta_num : ℚ) / (delta_den : ℚ) + 1 / 10000) * gsSqS B (i - 1) (by omega) sh2 := by
      have hD_pos_q : (0 : ℚ) < (D (i - 1) : ℚ) / (2 : ℚ) ^ P := by
        have := (abs_le.mp hD_sm).1; linarith
      have hD_hi : (D (i - 1) : ℚ) / (2 : ℚ) ^ P ≤ (1 + 1 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2 := by
        have := (abs_le.mp hD_sm).2; linarith
      have hnum_nn : 0 ≤ (delta_num : ℚ) / (delta_den : ℚ) := by
        have h1 : (0 : ℚ) < 1 / alpha := div_pos zero_lt_one (by linarith [inv.halpha_ge])
        nlinarith [halpha_def]
      calc _ ≤ ((delta_num : ℚ) / (delta_den : ℚ)) * ((1 + 1 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2) :=
          mul_le_mul_of_nonneg_left hD_hi hnum_nn
        _ ≤ ((delta_num : ℚ) / (delta_den : ℚ) + 1 / 10000) * gsSqS B (i - 1) (by omega) sh2 := by nlinarith
    have hltS : gsSqS B i hi sh2 + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqS B (i - 1) (by omega) sh2 <
        ((delta_num : ℚ) / (delta_den : ℚ) + 1 / 1000) * gsSqS B (i - 1) (by omega) sh2 := by
      have h1 := (abs_le.mp hRi_sm).1
      have h2 := (abs_le.mp hmu2d_err).1
      linarith
    unfold gsSqS at hltS
    have h2pos : (0 : ℚ) < (2 : ℚ) ^ sh2 := by positivity
    have hmul := mul_lt_mul_of_pos_right hltS h2pos
    have hL : (gsSqQ B i hi / (2 : ℚ) ^ sh2 + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 *
        (gsSqQ B (i - 1) (by omega) / (2 : ℚ) ^ sh2)) * (2 : ℚ) ^ sh2 =
        gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) := by
      field_simp [h2pos.ne']
    have hR : ((delta_num : ℚ) / (delta_den : ℚ) + 1 / 1000) *
        (gsSqQ B (i - 1) (by omega) / (2 : ℚ) ^ sh2) * (2 : ℚ) ^ sh2 =
        ((delta_num : ℚ) / (delta_den : ℚ) + 1 / 1000) * gsSqQ B (i - 1) (by omega) := by
      field_simp [h2pos.ne']
    rwa [hL, hR] at hmul
  · intro hge
    have hgeQ : ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) ≤
        (R_i : ℚ) / (2 : ℚ) ^ P + (mu2_d : ℚ) / (2 : ℚ) ^ P := by
      have h1 : (delta_num : ℚ) * (D (i - 1) : ℚ) ≤ (delta_den : ℚ) * ((R_i : ℚ) + (mu2_d : ℚ)) := by
        exact_mod_cast hge
      have h2 : (delta_num : ℚ) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) ≤
          (delta_den : ℚ) * ((R_i : ℚ) / (2 : ℚ) ^ P + (mu2_d : ℚ) / (2 : ℚ) ^ P) := by
        have hL : (delta_num : ℚ) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) =
            ((delta_num : ℚ) * (D (i - 1) : ℚ)) / (2 : ℚ) ^ P := by ring
        have hR : (delta_den : ℚ) * ((R_i : ℚ) / (2 : ℚ) ^ P + (mu2_d : ℚ) / (2 : ℚ) ^ P) =
            ((delta_den : ℚ) * ((R_i : ℚ) + (mu2_d : ℚ))) / (2 : ℚ) ^ P := by ring
        rw [hL, hR]; exact (div_le_div_iff_of_pos_right hP_pos).mpr h1
      have h3 := (div_le_div_iff_of_pos_right hdenQ).mpr h2
      have hL : (delta_num : ℚ) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) / (delta_den : ℚ) =
          ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by ring
      have hR : (delta_den : ℚ) * ((R_i : ℚ) / (2 : ℚ) ^ P + (mu2_d : ℚ) / (2 : ℚ) ^ P) / (delta_den : ℚ) =
          (R_i : ℚ) / (2 : ℚ) ^ P + (mu2_d : ℚ) / (2 : ℚ) ^ P := mul_div_cancel_left₀ _ hdenQ.ne'
      rwa [hL, hR] at h3
    have hD_lo : ((delta_num : ℚ) / (delta_den : ℚ) - 1 / 10000) * gsSqS B (i - 1) (by omega) sh2 ≤
        ((delta_num : ℚ) / (delta_den : ℚ)) * ((D (i - 1) : ℚ) / (2 : ℚ) ^ P) := by
      have hD_low : (1 - 1 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2 ≤ (D (i - 1) : ℚ) / (2 : ℚ) ^ P := by
        have := (abs_le.mp hD_sm).1; linarith
      have hnum_nn : 0 ≤ (delta_num : ℚ) / (delta_den : ℚ) := by
        have h1 : (0 : ℚ) < 1 / alpha := div_pos zero_lt_one (by linarith [inv.halpha_ge])
        nlinarith [halpha_def]
      calc _ ≤ ((delta_num : ℚ) / (delta_den : ℚ)) * ((1 - 1 / 10000 : ℚ) * gsSqS B (i - 1) (by omega) sh2) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hD_low hnum_nn
    have hmu_sq : (gsMuQ B i (i - 1) hi (by omega)) ^ 2 ≤ (501 / 1000 : ℚ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hmu_im1 2
    have hsum_hi : (R_i : ℚ) / (2 : ℚ) ^ P + (mu2_d : ℚ) / (2 : ℚ) ^ P ≤
        gsSqS B i hi sh2 + ((501 / 1000 : ℚ) ^ 2 + 9 / 10000) * gsSqS B (i - 1) (by omega) sh2 := by
      have h1 := (abs_le.mp hRi_sm).2
      have h2 := (abs_le.mp hmu2d_err).2
      nlinarith
    have hgs_ratio : (1 / alpha) * gsSqS B (i - 1) (by omega) sh2 ≤ gsSqS B i hi sh2 := by
      have h1 : ((delta_num : ℚ) / (delta_den : ℚ) - 1 / 1000 - (501 / 1000 : ℚ) ^ 2) *
          gsSqS B (i - 1) (by omega) sh2 ≤ gsSqS B i hi sh2 := by linarith
      exact (mul_le_mul_of_nonneg_right halpha_def hgs_im1.le).trans h1
    have hlov_s : gsSqS B (i - 1) (by omega) sh2 ≤ alpha * gsSqS B i hi sh2 := by
      have ha_pos : 0 < alpha := by linarith [inv.halpha_ge]
      have := mul_le_mul_of_nonneg_left hgs_ratio ha_pos.le
      rwa [← mul_assoc, mul_one_div_cancel ha_pos.ne', one_mul] at this
    have hlov_G : gsSqS B (i - 1) (by omega) sh2 * G (i - 1) ≤ alpha * gsSqS B i hi sh2 * G i := by
      rw [hG_eq]; exact mul_le_mul_of_nonneg_right hlov_s hGim1_pos.le
    have hR_tight : |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqS B i hi sh2| ≤
        (G i * (8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqS B i hi sh2 := by
      rw [hG_eq]
      calc |(R_i : ℚ) / (2 : ℚ) ^ P - gsSqS B i hi sh2|
          ≤ (71 / 100 : ℚ) * (G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqS B (i - 1) (by omega) sh2 := hRi_err
        _ ≤ (71 / 100 : ℚ) * (G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ P) * (alpha * gsSqS B i hi sh2) :=
            mul_le_mul_of_nonneg_left hlov_s (by positivity)
        _ = ((71 / 100 : ℚ) * alpha) * ((G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqS B i hi sh2) := by ring
        _ ≤ 1 * ((G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqS B i hi sh2) :=
            mul_le_mul_of_nonneg_right (by linarith [inv.halpha_le]) (mul_nonneg (by positivity) (gsSqS_pos B inv.hdet hi sh2).le)
        _ = (G (i - 1) * (8 : ℚ) ^ i / (2 : ℚ) ^ P) * gsSqS B i hi sh2 := one_mul _
    exact ⟨hlov_G, hR_tight⟩

-- =====================================================================
-- Section 3: Shifted Unreduced Cholesky & Backward Size-Reduction (`srLoopFn`)
-- =====================================================================

theorem fp_gen_gsRS_abs_le {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P sh2 : Nat} {alpha S1 G_sqrt : ℚ} {G : Nat → ℚ}
    (inv : FPCholeskyInvGen B MU D i P sh2 alpha G)
    (hi : i < k) {l : Nat} (hl : l < i) (hS1 : 0 ≤ S1)
    (hGsq_nn : 0 ≤ G_sqrt) (hGsq : G l ≤ G_sqrt ^ 2)
    (hrow : rowSqS B i hi sh2 ≤ S1 ^ 2) :
    |gsRS B i l hi (by omega) sh2| ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ l * gsSqS B l (by omega) sh2 := by
  have hgs_l := gsSqS_pos B inv.hdet (by omega : l < k) sh2
  have hcs := gsRS_sq_le_rowSqS_mul_gsSqS B hi (by omega : l < k) sh2
  have hlow := fp_gen_lower inv hl
  have hal : alpha ^ l ≤ (6 / 5 : ℚ) ^ (2 * l) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith [inv.halpha_ge]) (by linarith [inv.halpha_le] : alpha ≤ (6 / 5 : ℚ) ^ 2) l
  have hGl_nn : 0 ≤ G l := by linarith [inv.hG_ge1 l]
  have hsq : (gsRS B i l hi (by omega) sh2) ^ 2 ≤ (S1 * G_sqrt * (6 / 5 : ℚ) ^ l * gsSqS B l (by omega) sh2) ^ 2 := by
    calc (gsRS B i l hi (by omega) sh2) ^ 2
        ≤ rowSqS B i hi sh2 * gsSqS B l (by omega) sh2 := hcs
      _ ≤ S1 ^ 2 * gsSqS B l (by omega) sh2 := mul_le_mul_of_nonneg_right hrow hgs_l.le
      _ = S1 ^ 2 * gsSqS B l (by omega) sh2 * 1 := by ring
      _ ≤ S1 ^ 2 * gsSqS B l (by omega) sh2 * (alpha ^ l * (gsSqS B l (by omega) sh2 * G l)) :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
      _ ≤ S1 ^ 2 * gsSqS B l (by omega) sh2 * ((6 / 5 : ℚ) ^ (2 * l) * (gsSqS B l (by omega) sh2 * G_sqrt ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hal (mul_le_mul_of_nonneg_left hGsq hgs_l.le) (by positivity) (by positivity))
            (by positivity)
      _ = (S1 * G_sqrt * (6 / 5 : ℚ) ^ l * gsSqS B l (by omega) sh2) ^ 2 := by rw [mul_comm 2 l, pow_mul]; ring
  have h := sq_le_sq.mp hsq
  have hrhs_nn : (0 : ℚ) ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ l * gsSqS B l (by omega) sh2 := by positivity
  rwa [abs_of_nonneg hrhs_nn] at h

/-- Shifted + gap-weighted unreduced Cholesky error bound on row `i` (`rowSqS B i hi sh2 ≤ S1^2`). -/
theorem fp_cholesky_unreduced_err_gen {k : Nat} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {i P sh2 : Nat} {alpha S1 G_sqrt : ℚ} {G : Nat → ℚ}
    (inv : FPCholeskyInvGen B MU D i P sh2 alpha G)
    (hi : i < k) (hsh2 : sh2 ≤ P) (hS1 : 1 ≤ S1)
    (hGsq_ge1 : 1 ≤ G_sqrt) (hGsq : G k ≤ G_sqrt ^ 2)
    (hrow : rowSqS B i hi sh2 ≤ S1 ^ 2)
    (R_row MU_row : Nat → Int)
    (hR_def : ∀ j (hj : j < i), R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ (P - sh2) -
      ∑ l ∈ Finset.range j, (MU j l * R_row l) / ((2 : Int) ^ P))
    (hMU_def : ∀ j < i, MU_row j = (R_row j * (2 : Int) ^ P) / D j) :
    ∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2| ≤
        (G j * G_sqrt * (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤
        4 * (G j * G_sqrt * (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) := by
  have hik : i ≤ k := inv.hi
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hS1_pos : (0 : ℚ) < S1 := by linarith
  have hGsq_pos : (0 : ℚ) < G_sqrt := by linarith
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hgs_j := gsSqS_pos B inv.hdet (by omega : j < k) sh2
    have hGj_pos : 0 < G j := by linarith [inv.hG_ge1 j]
    have hR_err : |(R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2| ≤
        (G j * G_sqrt * (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
      by_cases hj0 : j = 0
      · subst hj0
        have h0 : R_row 0 = gramMat B ⟨i, hi⟩ ⟨0, by omega⟩ * (2 : Int) ^ (P - sh2) := by
          have := hR_def 0 hj
          simpa only [Finset.range_zero, Finset.sum_empty, sub_zero] using this
        have hch := gsRS_eq_cholesky B hi (by omega : 0 < k) sh2
        simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hch
        rw [h0, hch, gram_shift_div_pow hsh2, sub_self, abs_zero]
        positivity
      · have hj1 : 1 ≤ j := by omega
        have hR_j : (R_row j : ℚ) / (2 : ℚ) ^ P =
            (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) / (2 : ℚ) ^ sh2 -
            ∑ l : Fin j, ((((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
          rw [hR_def j hj, Int.cast_sub, sub_div, gram_shift_div_pow hsh2,
              Int.cast_sum, Finset.sum_div,
              Fin.sum_univ_eq_sum_range (fun l => (((MU j l * R_row l) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) j]
        have hch := gsRS_eq_cholesky B hi (by omega : j < k) sh2
        have hsub : (R_row j : ℚ) / (2 : ℚ) ^ P - gsRS B i j hi (by omega) sh2 =
            ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsRS B i l.val hi (by omega) sh2 -
              (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P) := by
          rw [hR_j, hch, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
        rw [hsub]
        have hsum_le : |∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega) * gsRS B i l.val hi (by omega) sh2 -
              (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)| ≤
            ∑ l : Fin j, ((4 * (48 / 5 : ℚ) ^ l.val + (502 / 1000 : ℚ) * (10 : ℚ) ^ l.val) * alpha ^ (j - l.val) +
              alpha ^ j) * (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
          calc _ ≤ ∑ l : Fin j, |gsMuQ B j l.val (by omega) (by omega) * gsRS B i l.val hi (by omega) sh2 -
                (((MU j l.val * R_row l.val) / ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ _ := Finset.sum_le_sum fun l _ => by
              have hlj : l.val < j := l.isLt
              rw [abs_sub_comm]
              have hpt := fp_prod_term_err (MU j l.val) (R_row l.val)
                (gsMuQ B j l.val (by omega) (by omega)) (gsRS B i l.val hi (by omega) sh2) P
              have hM_err := inv.hMU_err j l.val hj hlj
              have hM_abs : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤ 502 / 1000 := by
                have hGl : G l.val ≤ G k := inv.hG_mono l.val k (by omega)
                have h8 : (8 : ℚ) ^ l.val ≤ (8 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
                have hmul : G l.val * (8 : ℚ) ^ l.val ≤ G k * (8 : ℚ) ^ k :=
                  mul_le_mul hGl h8 (by positivity) (by linarith [inv.hG_ge1 k])
                have hsm : 4 * (G l.val * (8 : ℚ) ^ l.val / (2 : ℚ) ^ P) ≤ 1 / 1000 := by
                  rw [mul_div_assoc', div_le_iff₀ hP_pos]; linarith [inv.hG_big]
                have htri : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| ≤
                    |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| +
                    |gsMuQ B j l.val (by omega) (by omega)| := by
                  have h := abs_add_le ((MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega))
                    (gsMuQ B j l.val (by omega) (by omega))
                  rwa [sub_add_cancel] at h
                linarith [inv.hmu j l.val hj hlj]
              have hr_abs := fp_gen_gsRS_abs_le inv hi (by omega : l.val < i) hS1_pos.le hGsq_pos.le
                ((inv.hG_mono l.val k (by omega)).trans hGsq) hrow
              have hR_l := (ih l.val hlj (by omega)).1
              have hrat := fp_gen_ratio inv hlj.le hj
              have hlow := fp_gen_lower inv hj
              have h48 : (8 : ℚ) ^ l.val * (6 / 5 : ℚ) ^ l.val = (48 / 5 : ℚ) ^ l.val := by
                rw [← mul_pow]; norm_num
              have hGl_nn : 0 ≤ G l.val := by linarith [inv.hG_ge1 l.val]
              have ht1 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P - gsMuQ B j l.val (by omega) (by omega)| *
                  |gsRS B i l.val hi (by omega) sh2| ≤
                  (4 * (48 / 5 : ℚ) ^ l.val * alpha ^ (j - l.val)) * (G j * G_sqrt * S1 / (2 : ℚ) ^ P) *
                    gsSqS B j (by omega) sh2 := by
                calc _ ≤ (4 * (G l.val * (8 : ℚ) ^ l.val / (2 : ℚ) ^ P)) *
                      (S1 * G_sqrt * (6 / 5 : ℚ) ^ l.val * gsSqS B l.val (by omega) sh2) :=
                    mul_le_mul hM_err hr_abs (abs_nonneg _) (by positivity)
                  _ = 4 * ((8 : ℚ) ^ l.val * (6 / 5 : ℚ) ^ l.val) * (G_sqrt * S1 / (2 : ℚ) ^ P) *
                      (gsSqS B l.val (by omega) sh2 * G l.val) := by ring
                  _ ≤ 4 * ((8 : ℚ) ^ l.val * (6 / 5 : ℚ) ^ l.val) * (G_sqrt * S1 / (2 : ℚ) ^ P) *
                      (alpha ^ (j - l.val) * (gsSqS B j (by omega) sh2 * G j)) :=
                    mul_le_mul_of_nonneg_left hrat (by positivity)
                  _ = _ := by rw [h48]; ring
              have ht2 : |(MU j l.val : ℚ) / (2 : ℚ) ^ P| *
                  |(R_row l.val : ℚ) / (2 : ℚ) ^ P - gsRS B i l.val hi (by omega) sh2| ≤
                  ((502 / 1000 : ℚ) * (10 : ℚ) ^ l.val * alpha ^ (j - l.val)) *
                    (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
                calc _ ≤ (502 / 1000 : ℚ) * ((G l.val * G_sqrt * (10 : ℚ) ^ l.val * S1 / (2 : ℚ) ^ P) *
                      gsSqS B l.val (by omega) sh2) :=
                    mul_le_mul hM_abs hR_l (abs_nonneg _) (by norm_num)
                  _ = (502 / 1000 : ℚ) * (10 : ℚ) ^ l.val * (G_sqrt * S1 / (2 : ℚ) ^ P) *
                      (gsSqS B l.val (by omega) sh2 * G l.val) := by ring
                  _ ≤ (502 / 1000 : ℚ) * (10 : ℚ) ^ l.val * (G_sqrt * S1 / (2 : ℚ) ^ P) *
                      (alpha ^ (j - l.val) * (gsSqS B j (by omega) sh2 * G j)) :=
                    mul_le_mul_of_nonneg_left hrat (by positivity)
                  _ = _ := by ring
              have ht3 : 1 / (2 : ℚ) ^ P ≤ alpha ^ j * (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
                have hSG : (1 : ℚ) ≤ G_sqrt * S1 := by
                  calc (1 : ℚ) = 1 * 1 := by ring
                    _ ≤ G_sqrt * S1 := mul_le_mul hGsq_ge1 hS1 (by norm_num) hGsq_pos.le
                calc 1 / (2 : ℚ) ^ P = (1 / (2 : ℚ) ^ P) * 1 * 1 := by ring
                  _ ≤ (1 / (2 : ℚ) ^ P) * (alpha ^ j * (gsSqS B j (by omega) sh2 * G j)) * (G_sqrt * S1) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hlow (by positivity)) hSG (by norm_num) (by positivity)
                  _ = _ := by ring
              linarith [hpt]
        have hgeom := fp_unred_geom_sum_le (by linarith [inv.halpha_ge]) inv.halpha_le j hj1
        have hfact : ∑ l : Fin j, ((4 * (48 / 5 : ℚ) ^ l.val + (502 / 1000 : ℚ) * (10 : ℚ) ^ l.val) *
              alpha ^ (j - l.val) + alpha ^ j) * (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 =
            ((∑ l ∈ Finset.range j, (4 * (48 / 5 : ℚ) ^ l + (502 / 1000 : ℚ) * (10 : ℚ) ^ l) * alpha ^ (j - l)) +
              (j : ℚ) * alpha ^ j) * (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib,
              Fin.sum_univ_eq_sum_range (fun l => (4 * (48 / 5 : ℚ) ^ l + (502 / 1000 : ℚ) * (10 : ℚ) ^ l) * alpha ^ (j - l)) j,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hfact] at hsum_le
        calc _ ≤ ((∑ l ∈ Finset.range j, (4 * (48 / 5 : ℚ) ^ l + (502 / 1000 : ℚ) * (10 : ℚ) ^ l) * alpha ^ (j - l)) +
              (j : ℚ) * alpha ^ j) * (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := hsum_le
          _ ≤ (10 : ℚ) ^ j * (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgeom (by positivity)) hgs_j.le
          _ = (G j * G_sqrt * (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) * gsSqS B j (by omega) sh2 := by ring
    -- Quotient error for MU_row[j]
    have hD_low := (fp_gen_D_pos inv hj).1
    have hM_bound : |gsRS B i j hi (by omega) sh2 / gsSqS B j (by omega) sh2| ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ j := by
      have hr := fp_gen_gsRS_abs_le inv hi hj hS1_pos.le hGsq_pos.le
        ((inv.hG_mono j k (by omega)).trans hGsq) hrow
      rw [abs_div, abs_of_pos hgs_j, div_le_iff₀ hgs_j]; exact hr
    have hquot := fp_quot_err hgs_j hD_low hR_err (inv.hD_err j hj) hM_bound
    rw [gsRS_eq_mu_mul_gsSqS B inv.hdet hi (by omega) hj sh2, mul_div_cancel_right₀ _ hgs_j.ne',
        ← hMU_def j hj] at hquot
    have h48_10 : (8 : ℚ) ^ j * (6 / 5 : ℚ) ^ j ≤ (10 : ℚ) ^ j := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) j
    have h1_le : (1 : ℚ) ≤ G j * G_sqrt * (10 : ℚ) ^ j * S1 := by
      have h1 : (1 : ℚ) ≤ G j * G_sqrt := by
        simpa only [one_mul] using mul_le_mul (inv.hG_ge1 j) hGsq_ge1 (by norm_num) hGj_pos.le
      have h2 : (1 : ℚ) ≤ (10 : ℚ) ^ j * S1 := by
        simpa only [one_mul] using mul_le_mul (one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 10)) hS1 (by norm_num) (by positivity)
      calc (1 : ℚ) = 1 * 1 := by ring
        _ ≤ (G j * G_sqrt) * ((10 : ℚ) ^ j * S1) := mul_le_mul h1 h2 (by norm_num) (by positivity)
        _ = _ := by ring
    have hMU_err : |(MU_row j : ℚ) / (2 : ℚ) ^ P - gsMuQ B i j hi (by omega)| ≤
        4 * (G j * G_sqrt * (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ P) := by
      dsimp only at hquot
      have hterm2 : (S1 * G_sqrt * (6 / 5 : ℚ) ^ j) * (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P) ≤
          G j * G_sqrt * (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ P := by
        have hrew : (S1 * G_sqrt * (6 / 5 : ℚ) ^ j) * (G j * (8 : ℚ) ^ j / (2 : ℚ) ^ P) =
            (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * ((8 : ℚ) ^ j * (6 / 5 : ℚ) ^ j) := by ring
        rw [hrew]
        calc _ ≤ (G j * G_sqrt * S1 / (2 : ℚ) ^ P) * (10 : ℚ) ^ j :=
            mul_le_mul_of_nonneg_left h48_10 (by positivity)
          _ = _ := by ring
      have h1P : 1 / (2 : ℚ) ^ P ≤ G j * G_sqrt * (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ P :=
        (div_le_div_iff_of_pos_right hP_pos).mpr h1_le
      have hnn : (0 : ℚ) ≤ G j * G_sqrt * (10 : ℚ) ^ j * S1 / (2 : ℚ) ^ P := by positivity
      linarith [hquot, hterm2, h1P]
    exact ⟨hR_err, hMU_err⟩

/-- Stepwise invariant for shifted + gap-weighted 1-pass backward size-reduction (`srLoopFn`). -/
structure FPSizeRedInvGen {k : Nat} (B0 B_cur : Fin k → Fin k → Int) (MU : Nat → Nat → Int)
    (MU_cur : Nat → Int) (i rem P : Nat) (hi : i < k) (S1 G_max G_sqrt : ℚ) : Prop where
  hrem : rem ≤ i
  hlat : SameRowLat B_cur B0
  hdet : (Matrix.of B_cur).det = (Matrix.of B0).det
  hpref : ∀ a (ha : a < i), B_cur ⟨a, by omega⟩ = B0 ⟨a, by omega⟩
  hred : ∀ t, rem ≤ t → ∀ (ht2 : t < i), |gsMuQ B_cur i t hi (by omega)| ≤ 501 / 1000
  hmag : ∀ l (hl : l < rem), |gsMuQ B_cur i l hi (by omega)| + 2 ≤
    (8 / 5 : ℚ) ^ (i - rem) * (S1 * G_sqrt * (6 / 5 : ℚ) ^ i + 2)
  herr : ∀ l (hl : l < rem),
    |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤
      4 * (G_max * G_sqrt * (10 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) +
        (20 / 3 : ℚ) * ((8 / 5 : ℚ) ^ (i - rem) - 1) * (S1 * G_sqrt * (6 / 5 : ℚ) ^ i + 2) *
          (G_max * (8 : ℚ) ^ l / (2 : ℚ) ^ P)

/-- Single backward size-reduction step (`rem = j + 1 → j`) under `FPCholeskyInvGen`,
proving exact `|q|` and `|MU_cur|` bounds alongside `FPSizeRedInvGen` preservation. -/
theorem fp_size_reduce_step_gen {k : Nat} {B0 B_cur : Fin k → Fin k → Int} {MU : Nat → Nat → Int}
    {D : Nat → Int} {MU_cur : Nat → Int} {i j P sh2 : Nat} {alpha S1 G_sqrt : ℚ} {G : Nat → ℚ}
    (inv : FPCholeskyInvGen B0 MU D i P sh2 alpha G) (hi : i < k) (hP1 : 1 ≤ P)
    (hS1 : 1 ≤ S1) (hGsq_ge1 : 1 ≤ G_sqrt)
    (hP_unred : 7000 * G k * G_sqrt * (10 : ℚ) ^ k * S1 ≤ (2 : ℚ) ^ P)
    (sri : FPSizeRedInvGen B0 B_cur MU MU_cur i (j + 1) P hi S1 (G k) G_sqrt) :
    let q : Int := (MU_cur j + (2 : Int) ^ (P - 1)) / ((2 : Int) ^ P)
    let B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, lt_trans (Nat.lt_of_succ_le sri.hrem) hi⟩ q
    let MU_next := fun l => if l < j then MU_cur l - q * MU j l else MU_cur l
    |(q : ℚ)| ≤ 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1 ∧
    (∀ l, l < j + 1 → |(MU_cur l : ℚ) / (2 : ℚ) ^ P| ≤ 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1) ∧
    FPSizeRedInvGen B0 B_next MU MU_next i j P hi S1 (G k) G_sqrt := by
  have hik : i ≤ k := inv.hi
  have hj1 : j + 1 ≤ i := sri.hrem
  have hji : j < i := by omega
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hGk_pos : 0 < G k := by linarith [inv.hG_ge1 k]
  have hGsq_pos : 0 < G_sqrt := by linarith
  let U0 : ℚ := S1 * G_sqrt * (6 / 5 : ℚ) ^ i + 2
  have hU0_pos : 0 < U0 := by dsimp only [U0]; positivity
  have hU0_le : U0 ≤ 3 * S1 * G_sqrt * (6 / 5 : ℚ) ^ i := by
    have h65 : (1 : ℚ) ≤ (6 / 5 : ℚ) ^ i := one_le_pow₀ (by norm_num)
    have hSG : (1 : ℚ) ≤ S1 * G_sqrt := by
      simpa only [one_mul] using mul_le_mul hS1 hGsq_ge1 (by norm_num) (by linarith)
    have hmul : (1 : ℚ) ≤ S1 * G_sqrt * (6 / 5 : ℚ) ^ i :=
      by calc (1 : ℚ) = 1 * 1 := by ring
        _ ≤ (S1 * G_sqrt) * (6 / 5 : ℚ) ^ i := mul_le_mul hSG h65 (by norm_num) (by positivity)
    dsimp only [U0]; linarith
  have hdet_nz : (Matrix.of B_cur).det ≠ 0 := by rw [sri.hdet]; exact inv.hdet
  have hsub_mu_j : ∀ l (hl : l < j), gsMuQ B_cur j l (by omega) (by omega) = gsMuQ B0 j l (by omega) (by omega) := by
    have hb_same : ∀ t (ht : t < i), bStar B_cur t (by omega) = bStar B0 t (by omega) := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t iht =>
        intro ht; funext r
        conv_lhs => rw [bStar]
        conv_rhs => rw [bStar]
        dsimp only
        rw [congrFun (sri.hpref t ht) r]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        have hu := iht u.val u.isLt (by omega)
        have hru : (fun c => (B_cur ⟨t, by omega⟩ c : ℚ)) = fun c => (B0 ⟨t, by omega⟩ c : ℚ) := by
          funext c; rw [congrFun (sri.hpref t ht) c]
        simp only [hu, hru]
    intro l hl; unfold gsMuQ; rw [hb_same l (by omega)]
    have hrj : (fun r => (B_cur ⟨j, by omega⟩ r : ℚ)) = fun r => (B0 ⟨j, by omega⟩ r : ℚ) := by
      funext r; rw [congrFun (sri.hpref j hji) r]
    rw [hrj]
  let m : Nat := i - (j + 1)
  have hm_eq : i - j = m + 1 := by omega
  have herr_small : ∀ l (hl : l < j + 1), |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤ 1 / 1000 := by
    intro l hl
    have hel := sri.herr l hl
    have h85_le : (8 / 5 : ℚ) ^ m - 1 ≤ (8 / 5 : ℚ) ^ m := by linarith
    have hm_l : (8 / 5 : ℚ) ^ m * (8 : ℚ) ^ l ≤ (8 : ℚ) ^ (i - 1) := by
      calc (8 / 5 : ℚ) ^ m * (8 : ℚ) ^ l
          ≤ (8 : ℚ) ^ m * (8 : ℚ) ^ l :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by positivity)
        _ = (8 : ℚ) ^ (m + l) := (pow_add 8 m l).symm
        _ ≤ (8 : ℚ) ^ (i - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h8i : (8 : ℚ) ^ (i - 1) * (6 / 5 : ℚ) ^ i ≤ (1 / 8 : ℚ) * (10 : ℚ) ^ i := by
      have hi_eq : (8 : ℚ) ^ i = 8 * (8 : ℚ) ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [pow_succ]; ring
      have h48 : (8 : ℚ) ^ i * (6 / 5 : ℚ) ^ i ≤ (10 : ℚ) ^ i := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) i
      rw [hi_eq] at h48
      linarith
    have h10_le : (10 : ℚ) ^ l ≤ (10 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have h10i_le : (10 : ℚ) ^ i ≤ (10 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have ht1 : 4 * (G k * G_sqrt * (10 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) ≤ 4 / 7000 := by
      rw [mul_div_assoc', div_le_iff₀ hP_pos]
      have hmul : G k * G_sqrt * (10 : ℚ) ^ l * S1 ≤ G k * G_sqrt * (10 : ℚ) ^ k * S1 := by
        have : G k * G_sqrt * (10 : ℚ) ^ l ≤ G k * G_sqrt * (10 : ℚ) ^ k :=
          mul_le_mul_of_nonneg_left h10_le (by positivity)
        exact mul_le_mul_of_nonneg_right this (by linarith)
      linarith [hP_unred]
    have ht2 : (20 / 3 : ℚ) * ((8 / 5 : ℚ) ^ m - 1) * U0 * (G k * (8 : ℚ) ^ l / (2 : ℚ) ^ P) ≤ 3 / 7000 := by
      have hstep : ((8 / 5 : ℚ) ^ m - 1) * U0 * (G k * (8 : ℚ) ^ l) ≤
          (3 / 8 : ℚ) * (G k * G_sqrt * (10 : ℚ) ^ k * S1) := by
        calc ((8 / 5 : ℚ) ^ m - 1) * U0 * (G k * (8 : ℚ) ^ l)
            ≤ (8 / 5 : ℚ) ^ m * (3 * S1 * G_sqrt * (6 / 5 : ℚ) ^ i) * (G k * (8 : ℚ) ^ l) :=
              mul_le_mul_of_nonneg_right (mul_le_mul h85_le hU0_le hU0_pos.le (by positivity)) (by positivity)
          _ = 3 * G k * G_sqrt * S1 * (((8 / 5 : ℚ) ^ m * (8 : ℚ) ^ l) * (6 / 5 : ℚ) ^ i) := by ring
          _ ≤ 3 * G k * G_sqrt * S1 * ((8 : ℚ) ^ (i - 1) * (6 / 5 : ℚ) ^ i) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm_l (by positivity)) (by positivity)
          _ ≤ 3 * G k * G_sqrt * S1 * ((1 / 8 : ℚ) * (10 : ℚ) ^ i) :=
              mul_le_mul_of_nonneg_left h8i (by positivity)
          _ ≤ 3 * G k * G_sqrt * S1 * ((1 / 8 : ℚ) * (10 : ℚ) ^ k) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h10i_le (by norm_num)) (by positivity)
          _ = (3 / 8 : ℚ) * (G k * G_sqrt * (10 : ℚ) ^ k * S1) := by ring
      have hrew : (20 / 3 : ℚ) * ((8 / 5 : ℚ) ^ m - 1) * U0 * (G k * (8 : ℚ) ^ l / (2 : ℚ) ^ P) =
          (20 / 3 : ℚ) * (((8 / 5 : ℚ) ^ m - 1) * U0 * (G k * (8 : ℚ) ^ l)) / (2 : ℚ) ^ P := by ring
      rw [hrew, div_le_iff₀ hP_pos]; linarith [hP_unred, hstep]
    linarith [hel]
  have hm_le_i : (8 / 5 : ℚ) ^ m * U0 ≤ 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1 := by
    calc (8 / 5 : ℚ) ^ m * U0
        ≤ (8 / 5 : ℚ) ^ i * (3 * S1 * G_sqrt * (6 / 5 : ℚ) ^ i) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) hU0_le hU0_pos.le (by positivity)
      _ = 3 * ((8 / 5 : ℚ) ^ i * (6 / 5 : ℚ) ^ i) * G_sqrt * S1 := by ring
      _ = 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1 := by rw [← mul_pow]; norm_num
  have hMU_bnd : ∀ l, l < j + 1 → |(MU_cur l : ℚ) / (2 : ℚ) ^ P| ≤ 3 * (48 / 25 : ℚ) ^ i * G_sqrt * S1 := by
    intro l hl
    have htri : |(MU_cur l : ℚ) / (2 : ℚ) ^ P| ≤
        |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| + |gsMuQ B_cur i l hi (by omega)| := by
      have h := abs_add_le ((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega))
        (gsMuQ B_cur i l hi (by omega))
      rwa [sub_add_cancel] at h
    linarith [herr_small l hl, sri.hmag l hl, hm_le_i]
  intro q B_next MU_next
  have hq_rnd := round_div_pow2_err (MU_cur j) hP1
  have hq_err_j : |gsMuQ B_cur i j hi (by omega) - (q : ℚ)| ≤ 501 / 1000 := by
    have htri : |gsMuQ B_cur i j hi (by omega) - (q : ℚ)| ≤
        |(MU_cur j : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i j hi (by omega)| +
        |(MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)| := by
      rw [abs_sub_comm ((MU_cur j : ℚ) / (2 : ℚ) ^ P)]
      have h := abs_add_le (gsMuQ B_cur i j hi (by omega) - (MU_cur j : ℚ) / (2 : ℚ) ^ P)
        ((MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ))
      rwa [sub_add_sub_cancel] at h
    linarith [herr_small j (Nat.lt_succ_self j), hq_rnd]
  have hq_abs : |(q : ℚ)| ≤ (8 / 5 : ℚ) ^ m * U0 := by
    have htri : |(q : ℚ)| ≤ |(MU_cur j : ℚ) / (2 : ℚ) ^ P - (q : ℚ)| +
        |(MU_cur j : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i j hi (by omega)| +
        |gsMuQ B_cur i j hi (by omega)| := by
      have h1 := abs_add_le ((q : ℚ) - (MU_cur j : ℚ) / (2 : ℚ) ^ P) ((MU_cur j : ℚ) / (2 : ℚ) ^ P)
      rw [sub_add_cancel, abs_sub_comm] at h1
      have h2 := abs_add_le ((MU_cur j : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i j hi (by omega))
        (gsMuQ B_cur i j hi (by omega))
      rw [sub_add_cancel] at h2
      linarith
    linarith [hq_rnd, herr_small j (Nat.lt_succ_self j), sri.hmag j (Nat.lt_succ_self j)]
  have hne_ij : (⟨i, hi⟩ : Fin k) ≠ ⟨j, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hBnext_lat : SameRowLat B_next B0 :=
    sameRowLat_trans (sameRowLat_rowUpdate B_cur hne_ij q).symm sri.hlat
  have hBnext_det : (Matrix.of B_next).det = (Matrix.of B0).det := by
    rw [det_rowUpdate B_cur hne_ij q, sri.hdet]
  have hBnext_pref : ∀ a (ha : a < i), B_next ⟨a, by omega⟩ = B0 ⟨a, by omega⟩ := fun a ha => by
    have hne : (⟨a, by omega⟩ : Fin k) ≠ ⟨i, hi⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    funext r; dsimp only [B_next, rowUpdate]; rw [if_neg hne]; exact congrFun (sri.hpref a ha) r
  have hBnext_red : ∀ t, j ≤ t → ∀ (ht2 : t < i), |gsMuQ B_next i t hi (by omega)| ≤ 501 / 1000 := by
    intro t ht ht2
    rw [gsMuQ_rowUpdate B_cur hdet_nz hji hi ht2 q]
    by_cases hjt : j < t
    · simp only [hjt, ↓reduceIte]; exact sri.hred t (by omega) ht2
    · have htj : t = j := by omega
      subst htj; simp only [lt_irrefl, ↓reduceIte]; exact hq_err_j
  have hBnext_mag : ∀ l (hl : l < j), |gsMuQ B_next i l hi (by omega)| + 2 ≤ (8 / 5 : ℚ) ^ (i - j) * U0 := by
    intro l hl
    rw [gsMuQ_rowUpdate B_cur hdet_nz hji hi (by omega) q]
    simp only [show ¬(j < l) by omega, show ¬(l = j) by omega, ↓reduceIte]
    rw [hsub_mu_j l hl]
    have htri : |gsMuQ B_cur i l hi (by omega) - (q : ℚ) * gsMuQ B0 j l (by omega) (by omega)| ≤
        |gsMuQ B_cur i l hi (by omega)| + |(q : ℚ)| * |gsMuQ B0 j l (by omega) (by omega)| := by
      have h := abs_sub (gsMuQ B_cur i l hi (by omega)) ((q : ℚ) * gsMuQ B0 j l (by omega) (by omega))
      rwa [abs_mul] at h
    have hprod : |(q : ℚ)| * |gsMuQ B0 j l (by omega) (by omega)| ≤ ((8 / 5 : ℚ) ^ m * U0) * (501 / 1000) :=
      mul_le_mul hq_abs (inv.hmu j l hji hl) (abs_nonneg _) (by positivity)
    rw [hm_eq, pow_succ]
    have hmag_l : |gsMuQ B_cur i l hi (by omega)| + 2 ≤ (8 / 5 : ℚ) ^ m * U0 := sri.hmag l (by omega)
    have hrew : (8 / 5 : ℚ) ^ m * (8 / 5) * U0 = (8 / 5 : ℚ) * ((8 / 5 : ℚ) ^ m * U0) := by ring
    have hpos : (0 : ℚ) < (8 / 5 : ℚ) ^ m * U0 := by positivity
    rw [hrew]
    linarith [hmag_l, htri, hprod]
  have hBnext_err : ∀ l (hl : l < j),
      |(MU_next l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_next i l hi (by omega)| ≤
        4 * (G k * G_sqrt * (10 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) +
          (20 / 3 : ℚ) * ((8 / 5 : ℚ) ^ (i - j) - 1) * U0 * (G k * (8 : ℚ) ^ l / (2 : ℚ) ^ P) := by
    intro l hl
    dsimp only [MU_next]; simp only [hl, ↓reduceIte]
    rw [gsMuQ_rowUpdate B_cur hdet_nz hji hi (by omega) q]
    simp only [show ¬(j < l) by omega, show ¬(l = j) by omega, ↓reduceIte]
    rw [hsub_mu_j l hl]
    have hid : ((MU_cur l - q * MU j l : Int) : ℚ) / (2 : ℚ) ^ P -
        (gsMuQ B_cur i l hi (by omega) - (q : ℚ) * gsMuQ B0 j l (by omega) (by omega)) =
        ((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)) -
          (q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)) := by
      push_cast; ring
    rw [hid]
    have htri : |((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)) -
        (q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega))| ≤
        |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| +
          |(q : ℚ)| * |(MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)| := by
      have h := abs_sub ((MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega))
        ((q : ℚ) * ((MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)))
      rwa [abs_mul] at h
    have hMU_l_le : |(MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)| ≤
        4 * (G k * (8 : ℚ) ^ l / (2 : ℚ) ^ P) :=
      (inv.hMU_err j l hji hl).trans (mul_le_mul_of_nonneg_left
        ((div_le_div_iff_of_pos_right hP_pos).mpr (mul_le_mul_of_nonneg_right (inv.hG_mono l k (by omega)) (by positivity)))
        (by norm_num))
    have hq_err : |(q : ℚ)| * |(MU j l : ℚ) / (2 : ℚ) ^ P - gsMuQ B0 j l (by omega) (by omega)| ≤
        4 * ((8 / 5 : ℚ) ^ m * U0) * (G k * (8 : ℚ) ^ l / (2 : ℚ) ^ P) := by
      calc _ ≤ ((8 / 5 : ℚ) ^ m * U0) * (4 * (G k * (8 : ℚ) ^ l / (2 : ℚ) ^ P)) :=
          mul_le_mul hq_abs hMU_l_le (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have hstep_eq : (20 / 3 : ℚ) * ((8 / 5 : ℚ) ^ m - 1) + 4 * (8 / 5 : ℚ) ^ m =
        (20 / 3 : ℚ) * ((8 / 5 : ℚ) ^ (m + 1) - 1) := by rw [pow_succ]; ring
    rw [hm_eq]
    have herr_l : |(MU_cur l : ℚ) / (2 : ℚ) ^ P - gsMuQ B_cur i l hi (by omega)| ≤
        4 * (G k * G_sqrt * (10 : ℚ) ^ l * S1 / (2 : ℚ) ^ P) +
          (20 / 3 : ℚ) * ((8 / 5 : ℚ) ^ m - 1) * U0 * (G k * (8 : ℚ) ^ l / (2 : ℚ) ^ P) :=
      sri.herr l (by omega)
    have hcomb := add_le_add herr_l hq_err
    have hrew : (20 / 3 : ℚ) * ((8 / 5 : ℚ) ^ m - 1) * U0 * (G k * (8 : ℚ) ^ l / (2 : ℚ) ^ P) +
        4 * ((8 / 5 : ℚ) ^ m * U0) * (G k * (8 : ℚ) ^ l / (2 : ℚ) ^ P) =
        ((20 / 3 : ℚ) * ((8 / 5 : ℚ) ^ m - 1) + 4 * (8 / 5 : ℚ) ^ m) * U0 * (G k * (8 : ℚ) ^ l / (2 : ℚ) ^ P) := by ring
    rw [hstep_eq] at hrew
    linarith [htri, hcomb, hrew]
  exact ⟨hq_abs.trans hm_le_i, hMU_bnd,
    ⟨by omega, hBnext_lat, hBnext_det, hBnext_pref, hBnext_red, hBnext_mag, hBnext_err⟩⟩


end Submission.Step0
