import Submission.BlockLLLDefs
import Submission.AepsBounds
import Submission.AepsScheduleBounds
import Submission.AepsOpClosure

/-!
# Windowed `SrRowCert` (`a > 0`) & Schedule-Level `gsSqQ` Lower-Bound Preservation

Pure-math companion to `BlockLLL.lean`, `AepsBounds.lean`, `AepsScheduleBounds.lean`, and
`AepsOpClosure.lean` (zero edits to `LLLBounds.lean`):

1. `aeps_hwin_a_gt_0_of_gap`: discharges `BlockLLL.SrRowCert B i hi` (left disjunct using
   `C_lo : Nat → ℚ` + exact geometric sum) for `a > 0`, `i ≤ 31`, `M_gs = 2^59`, `M_row = 9 * 2^59`,
   `1 ≤ gsSqQ B 0`, Lovász on `[0, a)` and `[a, i)`, and boundary ratio `≤ (50/37)^16` across `a`.
2. `primal_svp_gsSqQ_lower`: if `B0` is LLL-reduced on `[a, c)` and `B'[a]` is a nonzero integer
   combination of `B0[a..c)`, then `gsSqQ B' a ≥ (37/50)^(c - 1 - a) * gsSqQ B0 a`.
3. `primal_svp_next_gsSqQ_lower`: if row `a` of `B` is the SVP of `π_a(B[a..c))`, then
   `gsSqQ B (a + 1) ≥ (3 / 4) * gsSqQ B a` (hence `≥ (37 / 50) * gsSqQ B a`), with NO size-reduction
   assumption on `(a + 1, a)`.
4. `rowSwap_adj_min_gsSqQ_le`: every adjacent Lovász swap preserves any lower bound `M_lo ≤ gsSqQ B t`
   on `[a, c)` (since both new GS norms are `≥ gsSqQ B i`).
5. `dual_enum_bD_fit_23_33`: `BlllBdBounds B` implies `bD G i * bD G j < 2 ^ (64 * (2 * 30) - 1)`
   for all `i ≤ 32, j ≤ 33` (needed by `DualAllFit` at op #1 `DualBlockEnum(23, 33)`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.AepsWindowCerts

open HermiteSVP.Gen HermiteSVP.DualBareiss HermiteSVP.DualBlockNorm
open HermiteSVP.EuclidInsert HermiteSVP.EuclidBridge HermiteSVP.EuclidGS
open HermiteSVP.AepsBounds HermiteSVP.AepsScheduleBounds HermiteSVP.AepsOpClosure
open HermiteSVP.Compose

section WindowCertAGt0

/-- Windowed `SrRowCert` for `a > 0`, `i ≤ 31`, `M_gs = 2^59`, `M_row = 9 * 2^59` (swapped rows):
given `1 ≤ gsSqQ B 0`, Lovász on `[0, a)` and `[a, i)`, and boundary ratio
`gsSqQ B l ≤ (50/37)^16 * (50/37)^(j - l) * gsSqQ B j` for `l < a ≤ j < i`,
discharges `BlockLLL.SrRowCert B i hi` unconditionally! -/
theorem aeps_hwin_a_gt_0_of_gap {k a i : Nat} (B : Fin k → Fin k → Int)
    (hi31 : i ≤ 31) (hik : i < k) (hai : a ≤ i)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59)
    (hrow_i : rowSqQ B i hik ≤ 9 * (2 : ℚ) ^ 59)
    (hgs0 : (1 : ℚ) ≤ gsSqQ B 0 (by omega))
    (hratio_lo : ∀ j (hja : j < a), ∀ l (hl : l < j),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega))
    (hratio_hi : ∀ j (haj : a ≤ j) (hji : j < i), ∀ l (hal : a ≤ l) (hlj : l < j),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega))
    (hbound : ∀ l (hla : l < a), ∀ j (haj : a ≤ j) (hji : j < i),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ 16 * ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega)) :
    SrRowCert B i hik := by
  left
  have hY_ge : (1 : ℚ) ≤ (291 : ℚ) / 128 := by norm_num
  have hA_ge : (1 : ℚ) ≤ (50 : ℚ) / 37 := by norm_num
  let W_min : ℚ := ((37 : ℚ) / 50) ^ 16
  let M_gs : ℚ := (2 : ℚ) ^ 59
  let M_row : ℚ := 9 * (2 : ℚ) ^ 59
  let W : Nat → ℚ := fun l => if l < a then W_min else 1
  let C_lo : Nat → ℚ := fun j => ((50 : ℚ) / 37) ^ (j + 16)
  have hW_min_pos : 0 < W_min := by norm_num [W_min]
  have hW_min_le1 : W_min ≤ 1 := by norm_num [W_min]
  have hinv_W_min : 1 / W_min = ((50 : ℚ) / 37) ^ 16 := by norm_num [W_min]
  have hcancel16 : ((50 : ℚ) / 37) ^ 16 * W_min = 1 := by norm_num [W_min]
  refine ⟨W_min, M_gs, M_row, C_lo, W, aepsDGen i M_gs M_row,
    fun _ _ => by dsimp only [C_lo]; positivity, hW_min_pos, by dsimp only [M_gs]; positivity,
    fun l _ => by dsimp only [W]; split_ifs <;> [exact le_rfl; exact hW_min_le1],
    fun l _ => by dsimp only [W]; split_ifs <;> [exact hW_min_le1; exact le_rfl],
    hgs, by rw [aepsDGen_self], hrow_i, ?_, ?_, ?_⟩
  · intro j hji
    refine ⟨aepsDGen_nonneg (by positivity) (by positivity),
      aepsDGen_step (by positivity) hji, ?_, ?_⟩
    · have hDj1 := aepsDGen_le_geom (i := i) (M_gs := M_gs) (M_row := M_row) (j := j + 1)
        (by positivity) (by positivity)
      have hY_le : ((291 : ℚ) / 128) ^ (i - (j + 1)) ≤ ((291 : ℚ) / 128) ^ 30 :=
        pow_le_pow_right₀ hY_ge (by omega)
      have hpow_eq : C_lo j * ((50 : ℚ) / 37) ^ (i - 1 - j) = ((50 : ℚ) / 37) ^ (i + 15) := by
        dsimp only [C_lo]; rw [← pow_add, show j + 16 + (i - 1 - j) = i + 15 by omega]
      have hA_le : ((50 : ℚ) / 37) ^ (i + 15) ≤ ((50 : ℚ) / 37) ^ 46 :=
        pow_le_pow_right₀ hA_ge (by omega)
      have hprod : ((50 : ℚ) / 37) ^ (i + 15) * aepsDGen i M_gs M_row (j + 1) ≤
          ((50 : ℚ) / 37) ^ 46 * (((291 : ℚ) / 128) ^ 30 * (M_row + 5 * M_gs)) := by
        have h1 := hDj1.trans (mul_le_mul_of_nonneg_right hY_le (by positivity))
        exact mul_le_mul hA_le h1 (aepsDGen_nonneg (by positivity) (by positivity)) (by positivity)
      have hnum : (33 : ℚ) / 32 * (((50 : ℚ) / 37) ^ 46 * (((291 : ℚ) / 128) ^ 30 * (M_row + 5 * M_gs))) + 33 / 4 <
          ((2 : ℚ) ^ 62) ^ 2 := by norm_num [M_gs, M_row]
      rw [hpow_eq]; linarith
    · have hDj := aepsDGen_le_geom (i := i) (M_gs := M_gs) (M_row := M_row) (j := j)
        (by positivity) (by positivity)
      have hY_le : ((291 : ℚ) / 128) ^ (i - j) ≤ ((291 : ℚ) / 128) ^ 31 :=
        pow_le_pow_right₀ hY_ge (by omega)
      have hAi_le : ((50 : ℚ) / 37) ^ i ≤ ((50 : ℚ) / 37) ^ 31 :=
        pow_le_pow_right₀ hA_ge hi31
      have hAi_ge : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ i := one_le_pow₀ hA_ge
      have hgeo_le : (((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37) ≤
          (((50 : ℚ) / 37) ^ 31 - 1) / ((13 : ℚ) / 37) := by linarith
      have hgeo_nn : (0 : ℚ) ≤ (((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37) := by linarith
      have hprod : ((((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37)) * aepsDGen i M_gs M_row j ≤
          ((((50 : ℚ) / 37) ^ 31 - 1) / ((13 : ℚ) / 37)) * (((291 : ℚ) / 128) ^ 31 * (M_row + 5 * M_gs)) := by
        have h1 := hDj.trans (mul_le_mul_of_nonneg_right hY_le (by positivity))
        exact mul_le_mul hgeo_le h1 (aepsDGen_nonneg (by positivity) (by positivity)) (by linarith)
      have hnum : ((((50 : ℚ) / 37) ^ 31 - 1) / ((13 : ℚ) / 37)) * ((50 : ℚ) / 37) ^ 16 *
          (((291 : ℚ) / 128) ^ 31 * (M_row + 5 * M_gs)) + 9 * (2 : ℚ) ^ 59 ≤ (2 : ℚ) ^ 125 := by
        norm_num [M_gs, M_row]
      rw [hinv_W_min]
      have hmul := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℚ) ≤ ((50 : ℚ) / 37) ^ 16)
      linarith
  · intro j hji
    dsimp only [C_lo, W]
    by_cases hja : j < a
    · rw [if_pos hja]
      have hcw : ((50 : ℚ) / 37) ^ (j + 16) * (gsSqQ B j (by omega) * W_min) =
          ((50 : ℚ) / 37) ^ j * gsSqQ B j (by omega) := by
        rw [pow_add]
        calc ((50 : ℚ) / 37) ^ j * ((50 : ℚ) / 37) ^ 16 * (gsSqQ B j (by omega) * W_min)
            = ((50 : ℚ) / 37) ^ j * (((50 : ℚ) / 37) ^ 16 * W_min) * gsSqQ B j (by omega) := by ring
          _ = ((50 : ℚ) / 37) ^ j * gsSqQ B j (by omega) := by rw [hcancel16, mul_one]
      rw [hcw]
      by_cases hj0 : j = 0
      · subst hj0; simpa using hgs0
      · have hr := hratio_lo j hja 0 (by omega)
        simp only [Nat.sub_zero] at hr
        exact hgs0.trans hr
    · rw [if_neg hja, mul_one]
      have hpow : ((50 : ℚ) / 37) ^ (j + 16) = ((50 : ℚ) / 37) ^ 16 * ((50 : ℚ) / 37) ^ j := by
        rw [pow_add, mul_comm]
      rw [hpow]
      by_cases ha0 : a = 0
      · have h16 : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ 16 := one_le_pow₀ hA_ge
        by_cases hj0 : j = 0
        · subst hj0; simp only [pow_zero, mul_one]
          nlinarith
        · have hr := hratio_hi j (by omega) hji 0 (by omega) (by omega)
          simp only [Nat.sub_zero] at hr
          have h1 : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ j * gsSqQ B j (by omega) := hgs0.trans hr
          nlinarith
      · have hb := hbound 0 (by omega) j (by omega) hji
        simp only [Nat.sub_zero] at hb
        linarith
  · intro j hji l hl
    dsimp only [W]
    by_cases hja : j < a
    · have hla : l < a := lt_trans hl hja
      rw [if_pos hla, if_pos hja]
      have hr := hratio_lo j hja l hl
      have hmul := mul_le_mul_of_nonneg_right hr hW_min_pos.le
      linarith
    · by_cases hla : l < a
      · rw [if_pos hla, if_neg hja, mul_one]
        have hb := hbound l hla j (by omega) hji
        have hmul := mul_le_mul_of_nonneg_right hb hW_min_pos.le
        have hrew : ((50 : ℚ) / 37) ^ 16 * ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega) * W_min =
            ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega) := by
          calc _ = (((50 : ℚ) / 37) ^ 16 * W_min) * (((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega)) := by ring
            _ = ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega) := by rw [hcancel16, one_mul]
        linarith
      · rw [if_neg hla, if_neg hja, mul_one, mul_one]
        exact hratio_hi j (by omega) hji l (by omega) hl

end WindowCertAGt0

section ScheduleGSSqQLower

variable {k : ℕ}

/-- **Primal SVP lower bound against the pre-SVP LLL-reduced window `[a, c)`:**
if `B0` is `99/100`-Lovász-reduced on `[a, c)` and `B'[a]` is a nonzero integer combination of
`B0[a..c)`, then `((37 : ℚ) / 50) ^ (c - 1 - a) * gsSqQ B0 a ≤ gsSqQ B' a`. -/
theorem primal_svp_gsSqQ_lower (B0 B' : Fin k → Fin k → ℤ)
    (hdet0 : (Matrix.of B0).det ≠ 0) (hdet' : (Matrix.of B').det ≠ 0)
    {a c : ℕ} (hac : a < c) (hck : c ≤ k)
    (hpre : ∀ i (hi : i < a), B' ⟨i, by omega⟩ = B0 ⟨i, by omega⟩)
    (z : ℕ → ℤ)
    (hcombo : ∀ r : Fin k, (B' ⟨a, by omega⟩ r : ℚ) =
      ∑ t ∈ Finset.Ico a c, if h : t < k then (z t : ℚ) * (B0 ⟨t, h⟩ r : ℚ) else 0)
    (hnz : ∃ t ∈ Finset.Ico a c, z t ≠ 0)
    (hlov : ∀ m (ham : a ≤ m) (hmc : m < c),
      gsSqQ B0 a (by omega) ≤ ((50 : ℚ) / 37) ^ (m - a) * gsSqQ B0 m (by omega)) :
    ((37 : ℚ) / 50) ^ (c - 1 - a) * gsSqQ B0 a (by omega) ≤ gsSqQ B' a (by omega) := by
  obtain ⟨m, hm_ico, hm_lt, hle_m⟩ :=
    gsSqQ_lower_of_window_combo B0 B' hdet0 hdet' hac hck hpre z hcombo hnz
  have ham : a ≤ m := (Finset.mem_Ico.mp hm_ico).1
  have hmc : m < c := (Finset.mem_Ico.mp hm_ico).2
  have hlov_m := hlov m ham hmc
  have hpow_le : ((50 : ℚ) / 37) ^ (m - a) ≤ ((50 : ℚ) / 37) ^ (c - 1 - a) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hgs_m_nn : 0 ≤ gsSqQ B0 m hm_lt := (bStar_props B0 hdet0 m hm_lt).2.1.le
  have h1 : gsSqQ B0 a (by omega) ≤ ((50 : ℚ) / 37) ^ (c - 1 - a) * gsSqQ B0 m hm_lt :=
    hlov_m.trans (mul_le_mul_of_nonneg_right hpow_le hgs_m_nn)
  have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg (by norm_num : (0 : ℚ) ≤ 37 / 50) (c - 1 - a))
  have hcancel : ((37 : ℚ) / 50) ^ (c - 1 - a) * (((50 : ℚ) / 37) ^ (c - 1 - a) * gsSqQ B0 m hm_lt) =
      gsSqQ B0 m hm_lt := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  rw [hcancel] at hmul
  exact hmul.trans hle_m

/-- **Post-SVP adjacent lower bound (no size-reduction assumption needed!):**
if row `a` of `B` is the shortest nonzero vector of `π_a(B[a..c))` (`a + 1 < c ≤ k`), then
`(3 : ℚ) / 4 * gsSqQ B a ≤ gsSqQ B (a + 1)` (hence `(37 / 50) * gsSqQ B a ≤ gsSqQ B (a + 1)`). -/
theorem primal_svp_next_gsSqQ_lower (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0)
    {a c : ℕ} (ha1c : a + 1 < c) (hck : c ≤ k)
    (hsvp : ∀ x : ℕ → ℤ, (∃ t ∈ Finset.Ico a c, x t ≠ 0) →
      gsSqQ B a (by omega) ≤ primalSqNormQ B a c x) :
    (3 : ℚ) / 4 * gsSqQ B a (by omega) ≤ gsSqQ B (a + 1) (by omega) := by
  have hak : a < k := by omega
  have ha1k : a + 1 < k := by omega
  let μ : ℚ := gsMuQ B (a + 1) a ha1k hak
  let q : ℤ := ⌊μ + 1 / 2⌋
  have hq_lo : (q : ℚ) ≤ μ + 1 / 2 := Int.floor_le (μ + 1 / 2)
  have hq_hi : μ + 1 / 2 < (q : ℚ) + 1 := Int.lt_floor_add_one (μ + 1 / 2)
  have hdiff_sq : (μ - (q : ℚ)) ^ 2 ≤ 1 / 4 := by nlinarith
  let x : ℕ → ℤ := fun t => if t = a + 1 then 1 else if t = a then -q else 0
  have hnz : ∃ t ∈ Finset.Ico a c, x t ≠ 0 :=
    ⟨a + 1, Finset.mem_Ico.mpr ⟨by omega, ha1c⟩, by simp [x]⟩
  have hpr := hsvp x hnz
  have hcoord_a : primalCoord B c x a = μ - (q : ℚ) := by
    unfold primalCoord
    rw [Finset.sum_eq_add a (a + 1) (by omega)]
    · have hu_aa : uN B a a = 1 := by simp [uN]
      have hu_aa1 : uN B a (a + 1) = μ := by
        simp [uN, muN, hak, ha1k, μ]
      simp [x, hu_aa, hu_aa1]
      ring
    · intro t _ ⟨ht1, ht2⟩; simp [x, ht1, ht2]
    · intro h; exfalso; exact h (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    · intro h; exfalso; exact h (Finset.mem_Ico.mpr ⟨by omega, ha1c⟩)
  have hcoord_a1 : primalCoord B c x (a + 1) = 1 := by
    unfold primalCoord
    rw [Finset.sum_eq_single (a + 1)]
    · simp [x, uN]
    · intro t ht hne
      have ht_ge : a + 1 ≤ t := (Finset.mem_Ico.mp ht).1
      simp [x, hne, show t ≠ a by omega]
    · intro h; exfalso; exact h (Finset.mem_Ico.mpr ⟨le_rfl, ha1c⟩)
  have hcoord_gt : ∀ j ∈ Finset.Ico a c, j ≠ a → j ≠ a + 1 → primalCoord B c x j = 0 := by
    intro j hj hj1 hj2
    have hj_ge : a + 2 ≤ j := by have := (Finset.mem_Ico.mp hj).1; omega
    unfold primalCoord
    exact Finset.sum_eq_zero fun t ht => by
      have ht_ge : j ≤ t := (Finset.mem_Ico.mp ht).1
      simp [x, show t ≠ a + 1 by omega, show t ≠ a by omega]
  have hpr_eq : primalSqNormQ B a c x =
      gsSqQ B a hak * (μ - (q : ℚ)) ^ 2 + gsSqQ B (a + 1) ha1k := by
    unfold primalSqNormQ
    rw [Finset.sum_eq_add a (a + 1) (by omega)]
    · rw [hcoord_a, hcoord_a1, ← gsSqQ_eq_gsSqN B hak, ← gsSqQ_eq_gsSqN B ha1k]
      ring
    · intro j hj ⟨hj1, hj2⟩; rw [hcoord_gt j hj hj1 hj2]; ring
    · intro h; exfalso; exact h (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    · intro h; exfalso; exact h (Finset.mem_Ico.mpr ⟨by omega, ha1c⟩)
  rw [hpr_eq] at hpr
  have hgs_a_nn : 0 ≤ gsSqQ B a hak := (bStar_props B hdet a hak).2.1.le
  nlinarith

/-- **Monotonicity of `min gsSqQ` under adjacent Lovász swaps:**
after `B' = rowSwap B ⟨i-1, _⟩ ⟨i, _⟩` when the `99/100`-Lovász condition fails at `i`,
every `gsSqQ B' t` (`t < k`) is bounded below by `M_lo` whenever `∀ t < k, M_lo ≤ gsSqQ B t`! -/
theorem rowSwap_adj_min_gsSqQ_le (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i < k)
    (hfail : (100 : ℤ) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)) <
      (99 : ℤ) * bD (gramMat B) i ^ 2 - (100 : ℤ) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2)
    {M_lo : ℚ} (hlo : ∀ t (ht : t < k), M_lo ≤ gsSqQ B t ht) :
    ∀ t (ht : t < k), M_lo ≤ gsSqQ (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩) t ht := by
  let B' := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩
  have hne : (⟨i - 1, by omega⟩ : Fin k) ≠ ⟨i, hik⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hdet' : (Matrix.of B').det ≠ 0 := by
    rw [det_rowSwap B hne]; exact neg_ne_zero.mpr hdet
  have hdm1_pos : (0 : ℚ) < (bD (gramMat B) (i - 1) : ℚ) := by
    exact_mod_cast bD_gram_pos B hdet (by omega)
  have hdi_pos : (0 : ℚ) < (bD (gramMat B) i : ℚ) := by
    exact_mod_cast bD_gram_pos B hdet (by omega)
  have hbD_im1 : bD (gramMat B') (i - 1) = bD (gramMat B) (i - 1) :=
    bD_rowSwap_adj_ne B hi1 hik (by omega) (by omega)
  have hge_im1 : gsSqQ B i hik ≤ gsSqQ B' (i - 1) (by omega) := by
    have h1 := gsSqQ_eq_bD_div B hdet hik
    have h2 := gsSqQ_eq_bD_div B' hdet' (by omega : i - 1 < k)
    let G := gramMat B
    have hsym : G.IsSymm := Matrix.IsSymm.ext fun a b => by
      simp [G, gramMat, mul_comm]
    have hd_im1_pos_Z : 0 < bD G (i - 1) := bD_gram_pos B hdet (by omega)
    have hstep := bareiss_step G (m := i - 1) (i := i) (j := i) (by omega) hik hik hd_im1_pos_Z.ne'
    rw [show i - 1 + 1 = i by omega, minorB_diag G hik, minorB_symm G hsym (i - 1) (i - 1) i,
        ← bD_rowSwap_adj_eq B hi1 hik] at hstep
    have hbd_ge_Z : bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1) ≤
        bD (gramMat B') i * bD (gramMat B) i := by
      have hsq_nn : 0 ≤ minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1) := mul_self_nonneg _
      nlinarith
    have hbd_ge : (bD (gramMat B) (i + 1) : ℚ) * (bD (gramMat B) (i - 1) : ℚ) ≤
        (bD (gramMat B') i : ℚ) * (bD (gramMat B) i : ℚ) := by
      exact_mod_cast hbd_ge_Z
    rw [h1, h2, show i - 1 + 1 = i by omega, hbD_im1, div_le_div_iff₀ hdi_pos hdm1_pos]
    linarith
  have hlt_im1 : gsSqQ B' (i - 1) (by omega) ≤ gsSqQ B (i - 1) (by omega) := by
    have h1 := gsSqQ_eq_bD_div B hdet (by omega : i - 1 < k)
    have h2 := gsSqQ_eq_bD_div B' hdet' (by omega : i - 1 < k)
    have hlt_bD := lll_swap_decreases_bD B hdet hi1 hik (delta_num := 99) (delta_den := 100)
      (by decide) hfail
    have hbd_le : (bD (gramMat B') i : ℚ) ≤ (bD (gramMat B) i : ℚ) := by
      have hltQ : (100 : ℚ) * (bD (gramMat B') i : ℚ) < (99 : ℚ) * (bD (gramMat B) i : ℚ) := by
        exact_mod_cast hlt_bD
      linarith
    rw [h1, h2, show i - 1 + 1 = i by omega, hbD_im1]
    exact div_le_div_of_nonneg_right hbd_le hdm1_pos.le
  have hge_i : gsSqQ B i hik ≤ gsSqQ B' i hik := by
    have hmul : gsSqQ B' (i - 1) (by omega) * gsSqQ B' i hik =
        gsSqQ B (i - 1) (by omega) * gsSqQ B i hik := by
      rw [gsSqQ_eq_bD_div B' hdet' (by omega : i - 1 < k), gsSqQ_eq_bD_div B' hdet' hik,
          gsSqQ_eq_bD_div B hdet (by omega : i - 1 < k), gsSqQ_eq_bD_div B hdet hik,
          show i - 1 + 1 = i by omega,
          bD_rowSwap_adj_ne B hi1 hik (m := i - 1) (by omega) (by omega),
          bD_rowSwap_adj_ne B hi1 hik (m := i + 1) (by omega) (by omega)]
      have h1 : (bD (gramMat B') i : ℚ) ≠ 0 := by exact_mod_cast (bD_gram_pos B' hdet' (by omega)).ne'
      have h2 : (bD (gramMat B) i : ℚ) ≠ 0 := by exact_mod_cast (bD_gram_pos B hdet (by omega)).ne'
      field_simp [h1, h2, hdm1_pos.ne']
    have hpos' : 0 < gsSqQ B' (i - 1) (by omega) := (bStar_props B' hdet' (i - 1) (by omega)).2.1
    have hpos_i : 0 < gsSqQ B i hik := (bStar_props B hdet i hik).2.1
    nlinarith
  intro t ht
  by_cases h1 : t = i - 1
  · subst t; exact (hlo i hik).trans hge_im1
  · by_cases h2 : t = i
    · subst t; exact (hlo i hik).trans hge_i
    · have heq : gsSqQ B' t ht = gsSqQ B t ht := by
        rw [gsSqQ_eq_bD_div B' hdet' ht, gsSqQ_eq_bD_div B hdet ht,
            bD_rowSwap_adj_ne B hi1 hik (m := t + 1) (by omega) (by omega),
            bD_rowSwap_adj_ne B hi1 hik (m := t) (by omega) (by omega)]
      rw [heq]; exact hlo t ht

end ScheduleGSSqQLower

section DualEnumFitHelpers

variable {k : ℕ}

/-- `BlllBdBounds B` implies `bD (gramMat B) r * bD (gramMat B) s < 2 ^ (64 * (2 * 30) - 1)`
for all `r ≤ 32, s ≤ 33` (used by `DualAllFit` at op #1 `DualBlockEnum(23, 33)`). -/
theorem dual_enum_bD_fit_23_33 (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0) (hk33 : k ≤ 33) (hbd : BlllBdBounds B)
    {r s : ℕ} (hrk : r ≤ k) (hr32 : r ≤ 32) (hsk : s ≤ k) (hs33 : s ≤ 33) :
    bD (gramMat B) r * bD (gramMat B) s < 2 ^ (64 * (2 * 30) - 1) := by
  have hr_le : (bD (gramMat B) r : ℚ) ≤ (2 : ℚ) ^ 1792 := hbd.le_32 hrk hr32
  have hs_le : (bD (gramMat B) s : ℚ) ≤ (2 : ℚ) ^ 1848 := hbd.le_33 hsk hs33
  have hr_nn : (0 : ℚ) ≤ (bD (gramMat B) r : ℚ) := by exact_mod_cast (bD_gram_pos B hdet hrk).le
  have hs_nn : (0 : ℚ) ≤ (bD (gramMat B) s : ℚ) := by exact_mod_cast (bD_gram_pos B hdet hsk).le
  have hQ : (bD (gramMat B) r : ℚ) * (bD (gramMat B) s : ℚ) < (2 : ℚ) ^ 3839 := by
    calc (bD (gramMat B) r : ℚ) * (bD (gramMat B) s : ℚ)
        ≤ (2 : ℚ) ^ 1792 * (2 : ℚ) ^ 1848 := mul_le_mul hr_le hs_le hs_nn (by positivity)
      _ = (2 : ℚ) ^ 3640 := by rw [← pow_add]
      _ < (2 : ℚ) ^ 3839 := pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) (by decide)
  change bD (gramMat B) r * bD (gramMat B) s < 2 ^ 3839
  exact_mod_cast hQ

end DualEnumFitHelpers

end HermiteSVP.AepsWindowCerts
