import Submission.LLLBounds

/-!
# Concrete Window-Bound Dischargers (`hwin`) for `dim-33` DP-Tree AEPS

Proves:
1. `aepsD`: exact backward recurrence `D j = (291/128) * D (j+1) + (99/16) * 2^55` matching
   `BlockLLL.run_block_lll`'s `hwin` precondition (`LLLBounds.lll_sr_mu_step_window`).
2. `aepsD_closed`: closed-form geometric upper bound `D j ≤ (291/128)^(i-j) * (M_row + 5 * 2^55)`
   (since `99/16 / (291/128 - 1) = 792/163 < 5`).
3. `aeps_hwin_a0_pow65`: exact verified `a = 0` (`i ≤ 32`, `C_lo = 1`, `W_min = 1`, `W ≡ 1`)
   discharger for `M_row = 2^65` (`q < 2^120` with ~4.75 bits margin, `row ≤ 2^122` with ~0.61 bits margin).
-/

set_option autoImplicit false

namespace HermiteSVP.AepsBounds

open scoped BigOperators
open HermiteSVP.Gen

/-- Exact backward recurrence matching `BlockLLL.run_block_lll`'s `hwin`. -/
def aepsD (i : Nat) (M_row : ℚ) (j : Nat) : ℚ :=
  if j < i then
    ((291 : ℚ) / 128) ^ (i - j) * (M_row + 5 * (2 : ℚ) ^ 56) - 5 * (2 : ℚ) ^ 56
  else M_row

theorem aepsD_self (i : Nat) (M_row : ℚ) : aepsD i M_row i = M_row := by
  simp [aepsD]

theorem aepsD_nonneg {i j : Nat} {M_row : ℚ} (hM : 0 ≤ M_row) : 0 ≤ aepsD i M_row j := by
  unfold aepsD
  split_ifs with h
  · have hpow : (1 : ℚ) ≤ ((291 : ℚ) / 128) ^ (i - j) :=
      one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 291 / 128)
    have hM0 : (0 : ℚ) ≤ 2 ^ 56 := by positivity
    nlinarith
  · exact hM

theorem aepsD_step {i j : Nat} {M_row : ℚ} (hji : j < i) :
    (291 : ℚ) / 128 * aepsD i M_row (j + 1) + (99 : ℚ) / 16 * (2 : ℚ) ^ 56 ≤ aepsD i M_row j := by
  have heq_sub : i - j = (i - (j + 1)) + 1 := by omega
  have hrhs : aepsD i M_row j =
      (291 : ℚ) / 128 * ((291 : ℚ) / 128) ^ (i - (j + 1)) * (M_row + 5 * (2 : ℚ) ^ 56) -
        5 * (2 : ℚ) ^ 56 := by
    simp only [aepsD, hji, ite_true, heq_sub, pow_succ]
    ring
  rw [hrhs]
  by_cases hlt : j + 1 < i
  · simp only [aepsD, hlt, ite_true]
    have hM0 : (0 : ℚ) ≤ 2 ^ 56 := by positivity
    linarith
  · have heq : j + 1 = i := by omega
    simp only [aepsD, heq, Nat.lt_irrefl, ite_false, Nat.sub_self, pow_zero, one_mul]
    have hM0 : (0 : ℚ) ≤ 2 ^ 56 := by positivity
    linarith

theorem aepsD_le_geom {i j : Nat} {M_row : ℚ} (hM : 0 ≤ M_row) :
    aepsD i M_row j ≤ ((291 : ℚ) / 128) ^ (i - j) * (M_row + 5 * (2 : ℚ) ^ 56) := by
  unfold aepsD
  split_ifs with h
  · have hM0 : (0 : ℚ) ≤ 2 ^ 56 := by positivity
    linarith
  · have hpow : (1 : ℚ) ≤ ((291 : ℚ) / 128) ^ (i - j) :=
      one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 291 / 128)
    have hM0 : (0 : ℚ) ≤ 2 ^ 56 := by positivity
    nlinarith

private theorem pow_291_128_le_pow_32 :
    ((291 : ℚ) / 128) ^ 32 * ((50 : ℚ) / 37) ^ 31 ≤ (2 : ℚ) ^ 52 := by
  norm_num

private theorem pow_291_128_31_mul_pow_50_37_31 :
    ((291 : ℚ) / 128) ^ 31 * ((50 : ℚ) / 37) ^ 31 ≤ (2 : ℚ) ^ 51 := by
  norm_num

/-- Concrete `hwin` numeric inequalities for `a = 0`, `i ≤ 32`, `C_lo = 1`, `W_min = 1`,
`M_row = 2 ^ 65`. Verified: worst `q` is `< 2^116 < 2^120`, worst `row` is `< 2^121.4 < 2^122`. -/
theorem aepsD_bounds_a0_pow65 {i j : Nat} (hi : i ≤ 32) (hji : j < i) :
    (33 : ℚ) / 32 * (1 * ((50 : ℚ) / 37) ^ (i - 1 - j) * aepsD i ((2 : ℚ) ^ 65) (j + 1)) + 33 / 4 <
      ((2 : ℚ) ^ 60) ^ 2 ∧
    32 * (1 / (1 : ℚ)) * ((50 : ℚ) / 37) ^ (i - 1) * aepsD i ((2 : ℚ) ^ 65) j + 9 * (2 : ℚ) ^ 56 ≤
      (2 : ℚ) ^ 122 := by
  have hM : (0 : ℚ) ≤ (2 : ℚ) ^ 65 := by positivity
  have hMs : (2 : ℚ) ^ 65 + 5 * (2 : ℚ) ^ 56 ≤ (2 : ℚ) ^ 66 := by norm_num
  have hY_ge : (1 : ℚ) ≤ 291 / 128 := by norm_num
  have hA_ge : (1 : ℚ) ≤ 50 / 37 := by norm_num
  constructor
  · have hDj1 := aepsD_le_geom (i := i) (j := j + 1) hM
    have hY_le : ((291 : ℚ) / 128) ^ (i - (j + 1)) ≤ ((291 : ℚ) / 128) ^ 31 :=
      pow_le_pow_right₀ hY_ge (by omega)
    have hA_le : ((50 : ℚ) / 37) ^ (i - 1 - j) ≤ ((50 : ℚ) / 37) ^ 31 :=
      pow_le_pow_right₀ hA_ge (by omega)
    have hprod : ((50 : ℚ) / 37) ^ (i - 1 - j) * aepsD i ((2 : ℚ) ^ 65) (j + 1) ≤
        ((50 : ℚ) / 37) ^ 31 * (((291 : ℚ) / 128) ^ 31 * (2 : ℚ) ^ 66) := by
      have h1 : aepsD i ((2 : ℚ) ^ 65) (j + 1) ≤ ((291 : ℚ) / 128) ^ 31 * (2 : ℚ) ^ 66 :=
        hDj1.trans (mul_le_mul hY_le hMs (by positivity) (by positivity))
      exact mul_le_mul hA_le h1 (aepsD_nonneg hM) (by positivity)
    have hYA := pow_291_128_31_mul_pow_50_37_31
    have hmid : ((50 : ℚ) / 37) ^ 31 * (((291 : ℚ) / 128) ^ 31 * (2 : ℚ) ^ 66) ≤ (2 : ℚ) ^ 117 := by
      calc ((50 : ℚ) / 37) ^ 31 * (((291 : ℚ) / 128) ^ 31 * (2 : ℚ) ^ 66)
          = (((291 : ℚ) / 128) ^ 31 * ((50 : ℚ) / 37) ^ 31) * (2 : ℚ) ^ 66 := by ring
        _ ≤ (2 : ℚ) ^ 51 * (2 : ℚ) ^ 66 := mul_le_mul_of_nonneg_right hYA (by positivity)
        _ = (2 : ℚ) ^ 117 := by norm_num
    have hfin := hprod.trans hmid
    simp only [one_mul]
    nlinarith
  · have hDj := aepsD_le_geom (i := i) (j := j) hM
    have hY_le : ((291 : ℚ) / 128) ^ (i - j) ≤ ((291 : ℚ) / 128) ^ 32 :=
      pow_le_pow_right₀ hY_ge (by omega)
    have hA_le : ((50 : ℚ) / 37) ^ (i - 1) ≤ ((50 : ℚ) / 37) ^ 31 :=
      pow_le_pow_right₀ hA_ge (by omega)
    have hnum : 32 * ((50 : ℚ) / 37) ^ 31 * (((291 : ℚ) / 128) ^ 32 * ((2 : ℚ) ^ 65 + 5 * (2 : ℚ) ^ 56)) +
        9 * (2 : ℚ) ^ 56 ≤ (2 : ℚ) ^ 122 := by norm_num
    have hprod : ((50 : ℚ) / 37) ^ (i - 1) * aepsD i ((2 : ℚ) ^ 65) j ≤
        ((50 : ℚ) / 37) ^ 31 * (((291 : ℚ) / 128) ^ 32 * ((2 : ℚ) ^ 65 + 5 * (2 : ℚ) ^ 56)) := by
      have h1 : aepsD i ((2 : ℚ) ^ 65) j ≤ ((291 : ℚ) / 128) ^ 32 * ((2 : ℚ) ^ 65 + 5 * (2 : ℚ) ^ 56) :=
        hDj.trans (mul_le_mul_of_nonneg_right hY_le (by positivity))
      exact mul_le_mul hA_le h1 (aepsD_nonneg hM) (by positivity)
    simp only [div_one, mul_one]
    nlinarith

/-- Package the `a = 0` `hwin` existential for `BlockLLL.run_block_lll` (`M_row = 2^65`). -/
theorem aeps_hwin_a0_pow65 {k i : Nat} (B : Fin k → Fin k → Int)
    (hk33 : k ≤ 33) (hi : i < k)
    (hrow_i : rowSqQ B i hi ≤ (2 : ℚ) ^ 65)
    (hlow : ∀ j (hji : j < i), (1 : ℚ) ≤ gsSqQ B j (by omega))
    (hratio : ∀ j (hji : j < i), ∀ l (hl : l < j),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega)) :
    ∃ (C_lo W_min M_row : ℚ) (W D : Nat → ℚ),
      0 ≤ C_lo ∧ 0 < W_min ∧
      (∀ l, l < i → W_min ≤ W l) ∧ (∀ l, l < i → W l ≤ 1) ∧
      M_row ≤ D i ∧ rowSqQ B i hi ≤ M_row ∧
      (∀ j (hji : j < i),
        0 ≤ D (j + 1) ∧
        (291 : ℚ) / 128 * D (j + 1) + (99 : ℚ) / 16 * (2 : ℚ) ^ 56 ≤ D j ∧
        (33 : ℚ) / 32 * (C_lo * ((50 : ℚ) / 37) ^ (i - 1 - j) * D (j + 1)) + 33 / 4 < ((2 : ℚ) ^ 60) ^ 2 ∧
        32 * (1 / W_min) * ((50 : ℚ) / 37) ^ (i - 1) * D j + 9 * (2 : ℚ) ^ 56 ≤ (2 : ℚ) ^ 122) ∧
      (∀ j (hji : j < i), (1 : ℚ) ≤ C_lo * (gsSqQ B j (by omega) * W j)) ∧
      (∀ j (hji : j < i), ∀ l (hl : l < j),
        gsSqQ B l (by omega) * W l ≤ ((50 : ℚ) / 37) ^ (j - l) * (gsSqQ B j (by omega) * W j)) := by
  refine ⟨1, 1, (2 : ℚ) ^ 65, fun _ => 1, aepsD i ((2 : ℚ) ^ 65),
    by norm_num, by norm_num, fun _ _ => le_rfl, fun _ _ => le_rfl,
    by rw [aepsD_self], hrow_i, ?_, ?_, ?_⟩
  · intro j hji
    have hb := aepsD_bounds_a0_pow65 (i := i) (j := j) (by omega) hji
    exact ⟨aepsD_nonneg (by positivity), aepsD_step hji, hb.1, hb.2⟩
  · intro j hji; simpa using hlow j hji
  · intro j hji l hl; simpa using hratio j hji l hl

/-- General backward recurrence parameterized by an arbitrary `M_gs` upper bound on `gsSqQ`
(allows tighter `M_gs ≤ 2^52` for `a > 0` windows, saving 3+ bits of headroom over `2^55`). -/
def aepsDGen (i : Nat) (M_gs M_row : ℚ) (j : Nat) : ℚ :=
  if j < i then
    ((291 : ℚ) / 128) ^ (i - j) * (M_row + 5 * M_gs) - 5 * M_gs
  else M_row

theorem aepsDGen_self (i : Nat) (M_gs M_row : ℚ) : aepsDGen i M_gs M_row i = M_row := by
  simp [aepsDGen]

theorem aepsDGen_nonneg {i j : Nat} {M_gs M_row : ℚ} (hG : 0 ≤ M_gs) (hM : 0 ≤ M_row) :
    0 ≤ aepsDGen i M_gs M_row j := by
  unfold aepsDGen
  split_ifs with h
  · have hpow : (1 : ℚ) ≤ ((291 : ℚ) / 128) ^ (i - j) :=
      one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 291 / 128)
    nlinarith
  · exact hM

theorem aepsDGen_step {i j : Nat} {M_gs M_row : ℚ} (hG : 0 ≤ M_gs) (hji : j < i) :
    (291 : ℚ) / 128 * aepsDGen i M_gs M_row (j + 1) + (99 : ℚ) / 16 * M_gs ≤
      aepsDGen i M_gs M_row j := by
  have heq_sub : i - j = (i - (j + 1)) + 1 := by omega
  have hrhs : aepsDGen i M_gs M_row j =
      (291 : ℚ) / 128 * ((291 : ℚ) / 128) ^ (i - (j + 1)) * (M_row + 5 * M_gs) - 5 * M_gs := by
    simp only [aepsDGen, hji, ite_true, heq_sub, pow_succ]
    ring
  rw [hrhs]
  by_cases hlt : j + 1 < i
  · simp only [aepsDGen, hlt, ite_true]; linarith
  · have heq : j + 1 = i := by omega
    simp only [aepsDGen, heq, Nat.lt_irrefl, ite_false, Nat.sub_self, pow_zero, one_mul]; linarith

/-- Two-regime weight function `W l = if l < a then 1 / C_gap else 1` (`C_gap ≥ 1`).
Pays the single boundary gap `C_gap` at `t = a` linearly once instead of per step. -/
def aepsGapW (a : Nat) (C_gap : ℚ) (l : Nat) : ℚ :=
  if l < a then 1 / C_gap else 1

theorem aepsGapW_bounds {a l : Nat} {C_gap : ℚ} (hC : 1 ≤ C_gap) :
    0 < 1 / C_gap ∧ 1 / C_gap ≤ aepsGapW a C_gap l ∧ aepsGapW a C_gap l ≤ 1 := by
  have hpos : 0 < 1 / C_gap := div_pos one_pos (by linarith)
  have hle1 : 1 / C_gap ≤ 1 := (div_le_one (by linarith)).mpr hC
  unfold aepsGapW
  split_ifs
  · exact ⟨hpos, le_rfl, hle1⟩
  · exact ⟨hpos, hle1, le_rfl⟩

/-- All 3 cases (`l < j < a`, `a ≤ l < j`, `l < a ≤ j`) satisfy the `C_rat = 1` weighted
ratio invariant under `aepsGapW a C_gap`. -/
theorem aepsGapW_ratio {k a i j l : Nat} {C_gap : ℚ} (B : Fin k → Fin k → Int)
    (hi : i < k) (hji : j < i) (hlj : l < j) (hC : 1 ≤ C_gap)
    (hpre : l < j → j < a →
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega))
    (hwin : a ≤ l → l < j → j < i →
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega))
    (hgap : l < a → a ≤ j → j < i →
      gsSqQ B l (by omega) ≤ C_gap * ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega)) :
    gsSqQ B l (by omega) * aepsGapW a C_gap l ≤
      ((50 : ℚ) / 37) ^ (j - l) * (gsSqQ B j (by omega) * aepsGapW a C_gap j) := by
  have hCpos : (0 : ℚ) < C_gap := by linarith
  by_cases hj : j < a
  · have hl : l < a := lt_trans hlj hj
    simp only [aepsGapW, hl, hj, ite_true]
    have h := hpre hlj hj
    have := mul_le_mul_of_nonneg_right h (le_of_lt (div_pos one_pos hCpos))
    linarith
  · by_cases hl : l < a
    · simp only [aepsGapW, hl, hj, ite_true, ite_false, mul_one]
      have h := hgap hl (not_lt.mp hj) hji
      calc gsSqQ B l (by omega) * (1 / C_gap)
          ≤ (C_gap * ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega)) * (1 / C_gap) :=
            mul_le_mul_of_nonneg_right h (le_of_lt (div_pos one_pos hCpos))
        _ = ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega) := by field_simp [hCpos.ne']
    · simp only [aepsGapW, hl, hj, ite_false, mul_one]
      exact hwin (not_lt.mp hl) hlj hji

/-- General lower bound: `1 ≤ C_gap * (gsSqQ B j * aepsGapW a C_gap j)` whenever
`1 ≤ gsSqQ B j` for all `j < i` (`C_gap ≥ 1`). -/
theorem aepsGapW_low {k a i j : Nat} {C_gap : ℚ} (B : Fin k → Fin k → Int)
    (hi : i < k) (hji : j < i) (hC : 1 ≤ C_gap)
    (h1 : (1 : ℚ) ≤ gsSqQ B j (by omega)) :
    (1 : ℚ) ≤ C_gap * (gsSqQ B j (by omega) * aepsGapW a C_gap j) := by
  have hCpos : (0 : ℚ) < C_gap := by linarith
  unfold aepsGapW
  split_ifs
  · calc (1 : ℚ) ≤ gsSqQ B j (by omega) := h1
      _ = C_gap * (gsSqQ B j (by omega) * (1 / C_gap)) := by field_simp [hCpos.ne']
  · rw [mul_one]
    exact h1.trans (by nlinarith)

theorem aepsDGen_le_geom {i j : Nat} {M_gs M_row : ℚ} (hG : 0 ≤ M_gs) (hM : 0 ≤ M_row) :
    aepsDGen i M_gs M_row j ≤ ((291 : ℚ) / 128) ^ (i - j) * (M_row + 5 * M_gs) := by
  unfold aepsDGen
  split_ifs with h
  · linarith
  · have hpow : (1 : ℚ) ≤ ((291 : ℚ) / 128) ^ (i - j) :=
      one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 291 / 128)
    nlinarith

private abbrev cGap20 : ℚ := (9 : ℚ) / 2 * ((50 : ℚ) / 37) ^ 20

private theorem cGap20_ge_one : (1 : ℚ) ≤ cGap20 := by
  unfold cGap20; norm_num

private theorem aeps_hwin_gap_of_bounds {k a i : Nat} {M_gs M_row : ℚ}
    (B : Fin k → Fin k → Int) (hi : i < k) (hG : 0 ≤ M_gs) (hM : 0 ≤ M_row)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs)
    (hrow_i : rowSqQ B i hi ≤ M_row)
    (hlow : ∀ j (hji : j < i), (1 : ℚ) ≤ gsSqQ B j (by omega))
    (hpre : ∀ l' j', (hl' : l' < j') → (hj' : j' < a) → (hj'i : j' < i) →
      gsSqQ B l' (by omega) ≤ ((50 : ℚ) / 37) ^ (j' - l') * gsSqQ B j' (by omega))
    (hwin_r : ∀ l' j', a ≤ l' → (hl' : l' < j') → (hj'i : j' < i) →
      gsSqQ B l' (by omega) ≤ ((50 : ℚ) / 37) ^ (j' - l') * gsSqQ B j' (by omega))
    (hgap_r : ∀ l' j', l' < a → a ≤ j' → (hl' : l' < j') → (hj'i : j' < i) →
      gsSqQ B l' (by omega) ≤ cGap20 * ((50 : ℚ) / 37) ^ (j' - l') * gsSqQ B j' (by omega))
    (hq_bnd : ∀ j (hji : j < i),
      (33 : ℚ) / 32 * (cGap20 * ((50 : ℚ) / 37) ^ (i - 1 - j) * aepsDGen i M_gs M_row (j + 1)) +
        33 / 4 < ((2 : ℚ) ^ 60) ^ 2)
    (hr_bnd : ∀ j (hji : j < i),
      32 * (1 / (1 / cGap20)) * ((50 : ℚ) / 37) ^ (i - 1) * aepsDGen i M_gs M_row j +
        9 * (2 : ℚ) ^ 56 ≤ (2 : ℚ) ^ 122) :
    ∃ (C_lo W_min M_gs' M_row' : ℚ) (W D : Nat → ℚ),
      0 ≤ C_lo ∧ 0 < W_min ∧ 0 ≤ M_gs' ∧
      (∀ l, l < i → W_min ≤ W l) ∧ (∀ l, l < i → W l ≤ 1) ∧
      (∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs') ∧
      M_row' ≤ D i ∧ rowSqQ B i hi ≤ M_row' ∧
      (∀ j (hji : j < i),
        0 ≤ D (j + 1) ∧
        (291 : ℚ) / 128 * D (j + 1) + (99 : ℚ) / 16 * M_gs' ≤ D j ∧
        (33 : ℚ) / 32 * (C_lo * ((50 : ℚ) / 37) ^ (i - 1 - j) * D (j + 1)) + 33 / 4 < ((2 : ℚ) ^ 60) ^ 2 ∧
        32 * (1 / W_min) * ((50 : ℚ) / 37) ^ (i - 1) * D j + 9 * (2 : ℚ) ^ 56 ≤ (2 : ℚ) ^ 122) ∧
      (∀ j (hji : j < i), (1 : ℚ) ≤ C_lo * (gsSqQ B j (by omega) * W j)) ∧
      (∀ j (hji : j < i), ∀ l (hl : l < j),
        gsSqQ B l (by omega) * W l ≤ ((50 : ℚ) / 37) ^ (j - l) * (gsSqQ B j (by omega) * W j)) := by
  have hCg := cGap20_ge_one
  refine ⟨cGap20, 1 / cGap20, M_gs, M_row, aepsGapW a cGap20, aepsDGen i M_gs M_row,
    by linarith, (aepsGapW_bounds (a := a) (l := 0) hCg).1, hG,
    fun l _ => (aepsGapW_bounds (a := a) (l := l) hCg).2.1,
    fun l _ => (aepsGapW_bounds (a := a) (l := l) hCg).2.2,
    hgs, by rw [aepsDGen_self], hrow_i,
    fun j hji => ⟨aepsDGen_nonneg hG hM, aepsDGen_step hG hji, hq_bnd j hji, hr_bnd j hji⟩,
    fun j hji => aepsGapW_low B hi hji hCg (hlow j hji),
    fun j hji l hlj => aepsGapW_ratio B hi hji hlj hCg
      (fun h1 h2 => hpre l j h1 h2 hji)
      (fun h1 h2 h3 => hwin_r l j h1 h2 h3)
      (fun h1 h2 h3 => hgap_r l j h1 h2 hlj h3)⟩

/-- Verified `a > 0` `hwin` discharger for rows `i ≤ 19` (`M_gs = 2^52`, `M_row = 2^75`). -/
theorem aeps_hwin_gap_19_pow75 {k a i : Nat} (B : Fin k → Fin k → Int)
    (hi : i < k) (hi19 : i ≤ 19)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 52)
    (hrow_i : rowSqQ B i hi ≤ (2 : ℚ) ^ 75)
    (hlow : ∀ j (hji : j < i), (1 : ℚ) ≤ gsSqQ B j (by omega))
    (hpre : ∀ l' j', (hl' : l' < j') → (hj' : j' < a) → (hj'i : j' < i) →
      gsSqQ B l' (by omega) ≤ ((50 : ℚ) / 37) ^ (j' - l') * gsSqQ B j' (by omega))
    (hwin_r : ∀ l' j', a ≤ l' → (hl' : l' < j') → (hj'i : j' < i) →
      gsSqQ B l' (by omega) ≤ ((50 : ℚ) / 37) ^ (j' - l') * gsSqQ B j' (by omega))
    (hgap_r : ∀ l' j', l' < a → a ≤ j' → (hl' : l' < j') → (hj'i : j' < i) →
      gsSqQ B l' (by omega) ≤ cGap20 * ((50 : ℚ) / 37) ^ (j' - l') * gsSqQ B j' (by omega)) :
    ∃ (C_lo W_min M_gs M_row : ℚ) (W D : Nat → ℚ),
      0 ≤ C_lo ∧ 0 < W_min ∧ 0 ≤ M_gs ∧
      (∀ l, l < i → W_min ≤ W l) ∧ (∀ l, l < i → W l ≤ 1) ∧
      (∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs) ∧
      M_row ≤ D i ∧ rowSqQ B i hi ≤ M_row ∧
      (∀ j (hji : j < i),
        0 ≤ D (j + 1) ∧
        (291 : ℚ) / 128 * D (j + 1) + (99 : ℚ) / 16 * M_gs ≤ D j ∧
        (33 : ℚ) / 32 * (C_lo * ((50 : ℚ) / 37) ^ (i - 1 - j) * D (j + 1)) + 33 / 4 < ((2 : ℚ) ^ 60) ^ 2 ∧
        32 * (1 / W_min) * ((50 : ℚ) / 37) ^ (i - 1) * D j + 9 * (2 : ℚ) ^ 56 ≤ (2 : ℚ) ^ 122) ∧
      (∀ j (hji : j < i), (1 : ℚ) ≤ C_lo * (gsSqQ B j (by omega) * W j)) ∧
      (∀ j (hji : j < i), ∀ l (hl : l < j),
        gsSqQ B l (by omega) * W l ≤ ((50 : ℚ) / 37) ^ (j - l) * (gsSqQ B j (by omega) * W j)) := by
  have hY : (1 : ℚ) ≤ 291 / 128 := by norm_num
  have hA : (1 : ℚ) ≤ 50 / 37 := by norm_num
  have hCg := cGap20_ge_one
  apply aeps_hwin_gap_of_bounds B hi (by positivity) (by positivity) hgs hrow_i hlow hpre hwin_r hgap_r
  · intro j hji
    have hD := (aepsDGen_le_geom (i := i) (j := j + 1) (M_gs := (2 : ℚ) ^ 52) (M_row := (2 : ℚ) ^ 75) (by positivity) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY (by omega : i - (j + 1) ≤ 18)) (by positivity))
    have hAp := pow_le_pow_right₀ hA (by omega : i - 1 - j ≤ 18)
    have h1 : cGap20 * ((50 : ℚ) / 37) ^ (i - 1 - j) * aepsDGen i ((2 : ℚ) ^ 52) ((2 : ℚ) ^ 75) (j + 1) ≤
        cGap20 * ((50 : ℚ) / 37) ^ 18 * (((291 : ℚ) / 128) ^ 18 * ((2 : ℚ) ^ 75 + 5 * (2 : ℚ) ^ 52)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hAp (by linarith)) hD (aepsDGen_nonneg (by positivity) (by positivity)) (by positivity)
    have hnum : (33 : ℚ) / 32 * (cGap20 * ((50 : ℚ) / 37) ^ 18 * (((291 : ℚ) / 128) ^ 18 * ((2 : ℚ) ^ 75 + 5 * (2 : ℚ) ^ 52))) + 33 / 4 < ((2 : ℚ) ^ 60) ^ 2 := by
      unfold cGap20; norm_num
    nlinarith
  · intro j hji
    have hD := (aepsDGen_le_geom (i := i) (j := j) (M_gs := (2 : ℚ) ^ 52) (M_row := (2 : ℚ) ^ 75) (by positivity) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY (by omega : i - j ≤ 19)) (by positivity))
    have hAp := pow_le_pow_right₀ hA (by omega : i - 1 ≤ 18)
    have h1 : 1 / (1 / cGap20) = cGap20 := one_div_one_div cGap20
    rw [h1]
    have h2 : cGap20 * ((50 : ℚ) / 37) ^ (i - 1) * aepsDGen i ((2 : ℚ) ^ 52) ((2 : ℚ) ^ 75) j ≤
        cGap20 * ((50 : ℚ) / 37) ^ 18 * (((291 : ℚ) / 128) ^ 19 * ((2 : ℚ) ^ 75 + 5 * (2 : ℚ) ^ 52)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hAp (by linarith)) hD (aepsDGen_nonneg (by positivity) (by positivity)) (by positivity)
    have hnum : 32 * (cGap20 * ((50 : ℚ) / 37) ^ 18 * (((291 : ℚ) / 128) ^ 19 * ((2 : ℚ) ^ 75 + 5 * (2 : ℚ) ^ 52))) + 9 * (2 : ℚ) ^ 56 ≤ (2 : ℚ) ^ 122 := by
      unfold cGap20; norm_num
    nlinarith

/-- Verified `a > 0` `hwin` discharger for rows `i ≤ 30` (`M_gs = 2^52`, `M_row = 2^56`). -/
theorem aeps_hwin_gap_30_pow56 {k a i : Nat} (B : Fin k → Fin k → Int)
    (hi : i < k) (hi30 : i ≤ 30)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 52)
    (hrow_i : rowSqQ B i hi ≤ (2 : ℚ) ^ 56)
    (hlow : ∀ j (hji : j < i), (1 : ℚ) ≤ gsSqQ B j (by omega))
    (hpre : ∀ l' j', (hl' : l' < j') → (hj' : j' < a) → (hj'i : j' < i) →
      gsSqQ B l' (by omega) ≤ ((50 : ℚ) / 37) ^ (j' - l') * gsSqQ B j' (by omega))
    (hwin_r : ∀ l' j', a ≤ l' → (hl' : l' < j') → (hj'i : j' < i) →
      gsSqQ B l' (by omega) ≤ ((50 : ℚ) / 37) ^ (j' - l') * gsSqQ B j' (by omega))
    (hgap_r : ∀ l' j', l' < a → a ≤ j' → (hl' : l' < j') → (hj'i : j' < i) →
      gsSqQ B l' (by omega) ≤ cGap20 * ((50 : ℚ) / 37) ^ (j' - l') * gsSqQ B j' (by omega)) :
    ∃ (C_lo W_min M_gs M_row : ℚ) (W D : Nat → ℚ),
      0 ≤ C_lo ∧ 0 < W_min ∧ 0 ≤ M_gs ∧
      (∀ l, l < i → W_min ≤ W l) ∧ (∀ l, l < i → W l ≤ 1) ∧
      (∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs) ∧
      M_row ≤ D i ∧ rowSqQ B i hi ≤ M_row ∧
      (∀ j (hji : j < i),
        0 ≤ D (j + 1) ∧
        (291 : ℚ) / 128 * D (j + 1) + (99 : ℚ) / 16 * M_gs ≤ D j ∧
        (33 : ℚ) / 32 * (C_lo * ((50 : ℚ) / 37) ^ (i - 1 - j) * D (j + 1)) + 33 / 4 < ((2 : ℚ) ^ 60) ^ 2 ∧
        32 * (1 / W_min) * ((50 : ℚ) / 37) ^ (i - 1) * D j + 9 * (2 : ℚ) ^ 56 ≤ (2 : ℚ) ^ 122) ∧
      (∀ j (hji : j < i), (1 : ℚ) ≤ C_lo * (gsSqQ B j (by omega) * W j)) ∧
      (∀ j (hji : j < i), ∀ l (hl : l < j),
        gsSqQ B l (by omega) * W l ≤ ((50 : ℚ) / 37) ^ (j - l) * (gsSqQ B j (by omega) * W j)) := by
  have hY : (1 : ℚ) ≤ 291 / 128 := by norm_num
  have hA : (1 : ℚ) ≤ 50 / 37 := by norm_num
  have hCg := cGap20_ge_one
  apply aeps_hwin_gap_of_bounds B hi (by positivity) (by positivity) hgs hrow_i hlow hpre hwin_r hgap_r
  · intro j hji
    have hD := (aepsDGen_le_geom (i := i) (j := j + 1) (M_gs := (2 : ℚ) ^ 52) (M_row := (2 : ℚ) ^ 56) (by positivity) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY (by omega : i - (j + 1) ≤ 29)) (by positivity))
    have hAp := pow_le_pow_right₀ hA (by omega : i - 1 - j ≤ 29)
    have h1 : cGap20 * ((50 : ℚ) / 37) ^ (i - 1 - j) * aepsDGen i ((2 : ℚ) ^ 52) ((2 : ℚ) ^ 56) (j + 1) ≤
        cGap20 * ((50 : ℚ) / 37) ^ 29 * (((291 : ℚ) / 128) ^ 29 * ((2 : ℚ) ^ 56 + 5 * (2 : ℚ) ^ 52)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hAp (by linarith)) hD (aepsDGen_nonneg (by positivity) (by positivity)) (by positivity)
    have hnum : (33 : ℚ) / 32 * (cGap20 * ((50 : ℚ) / 37) ^ 29 * (((291 : ℚ) / 128) ^ 29 * ((2 : ℚ) ^ 56 + 5 * (2 : ℚ) ^ 52))) + 33 / 4 < ((2 : ℚ) ^ 60) ^ 2 := by
      unfold cGap20; norm_num
    nlinarith
  · intro j hji
    have hD := (aepsDGen_le_geom (i := i) (j := j) (M_gs := (2 : ℚ) ^ 52) (M_row := (2 : ℚ) ^ 56) (by positivity) (by positivity)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY (by omega : i - j ≤ 30)) (by positivity))
    have hAp := pow_le_pow_right₀ hA (by omega : i - 1 ≤ 29)
    have h1 : 1 / (1 / cGap20) = cGap20 := one_div_one_div cGap20
    rw [h1]
    have h2 : cGap20 * ((50 : ℚ) / 37) ^ (i - 1) * aepsDGen i ((2 : ℚ) ^ 52) ((2 : ℚ) ^ 56) j ≤
        cGap20 * ((50 : ℚ) / 37) ^ 29 * (((291 : ℚ) / 128) ^ 30 * ((2 : ℚ) ^ 56 + 5 * (2 : ℚ) ^ 52)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hAp (by linarith)) hD (aepsDGen_nonneg (by positivity) (by positivity)) (by positivity)
    have hnum : 32 * (cGap20 * ((50 : ℚ) / 37) ^ 29 * (((291 : ℚ) / 128) ^ 30 * ((2 : ℚ) ^ 56 + 5 * (2 : ℚ) ^ 52))) + 9 * (2 : ℚ) ^ 56 ≤ (2 : ℚ) ^ 122 := by
      unfold cGap20; norm_num
    nlinarith

/-- `M_gs = 2^59`, `a = 0`, `M_row = 2^65` version of `aeps_hwin_a0_pow65` (for `BlockLLL` at `2^59`). -/
theorem aeps_hwin_a0_pow65_2p59 {k i : Nat} (B : Fin k → Fin k → Int)
    (hk33 : k ≤ 33) (hi : i < k)
    (hrow_i : rowSqQ B i hi ≤ (2 : ℚ) ^ 65)
    (hlow : ∀ j (hji : j < i), (1 : ℚ) ≤ gsSqQ B j (by omega))
    (hratio : ∀ j (hji : j < i), ∀ l (hl : l < j),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega)) :
    ∃ (C_lo W_min M_row : ℚ) (W D : Nat → ℚ),
      0 ≤ C_lo ∧ 0 < W_min ∧
      (∀ l, l < i → W_min ≤ W l) ∧ (∀ l, l < i → W l ≤ 1) ∧
      M_row ≤ D i ∧ rowSqQ B i hi ≤ M_row ∧
      (∀ j (hji : j < i),
        0 ≤ D (j + 1) ∧
        (291 : ℚ) / 128 * D (j + 1) + (99 : ℚ) / 16 * (2 : ℚ) ^ 59 ≤ D j ∧
        (33 : ℚ) / 32 * (C_lo * ((50 : ℚ) / 37) ^ (i - 1 - j) * D (j + 1)) + 33 / 4 < ((2 : ℚ) ^ 60) ^ 2 ∧
        32 * (1 / W_min) * ((50 : ℚ) / 37) ^ (i - 1) * D j + 9 * (2 : ℚ) ^ 59 ≤ (2 : ℚ) ^ 122) ∧
      (∀ j (hji : j < i), (1 : ℚ) ≤ C_lo * (gsSqQ B j (by omega) * W j)) ∧
      (∀ j (hji : j < i), ∀ l (hl : l < j),
        gsSqQ B l (by omega) * W l ≤ ((50 : ℚ) / 37) ^ (j - l) * (gsSqQ B j (by omega) * W j)) := by
  have hY_ge : (1 : ℚ) ≤ (291 : ℚ) / 128 := by norm_num
  have hA_ge : (1 : ℚ) ≤ (50 : ℚ) / 37 := by norm_num
  refine ⟨1, 1, (2 : ℚ) ^ 65, fun _ => 1, aepsDGen i ((2 : ℚ) ^ 59) ((2 : ℚ) ^ 65),
    by norm_num, by norm_num, fun _ _ => le_rfl, fun _ _ => le_rfl,
    by rw [aepsDGen_self], hrow_i, ?_, ?_, ?_⟩
  · intro j hji
    refine ⟨aepsDGen_nonneg (by positivity) (by positivity),
      aepsDGen_step (by positivity) hji, ?_, ?_⟩
    · have hDj1 := aepsDGen_le_geom (i := i) (M_gs := (2 : ℚ) ^ 59) (M_row := (2 : ℚ) ^ 65) (j := j + 1) (by positivity) (by positivity)
      have hY_le : ((291 : ℚ) / 128) ^ (i - (j + 1)) ≤ ((291 : ℚ) / 128) ^ 31 :=
        pow_le_pow_right₀ hY_ge (by omega)
      have hA_le : ((50 : ℚ) / 37) ^ (i - 1 - j) ≤ ((50 : ℚ) / 37) ^ 31 :=
        pow_le_pow_right₀ hA_ge (by omega)
      have hprod : ((50 : ℚ) / 37) ^ (i - 1 - j) * aepsDGen i ((2 : ℚ) ^ 59) ((2 : ℚ) ^ 65) (j + 1) ≤
          ((50 : ℚ) / 37) ^ 31 * (((291 : ℚ) / 128) ^ 31 * ((2 : ℚ) ^ 65 + 5 * (2 : ℚ) ^ 59)) := by
        have h1 := hDj1.trans (mul_le_mul_of_nonneg_right hY_le (by positivity))
        exact mul_le_mul hA_le h1 (aepsDGen_nonneg (by positivity) (by positivity)) (by positivity)
      have hnum : (33 : ℚ) / 32 * (((50 : ℚ) / 37) ^ 31 * (((291 : ℚ) / 128) ^ 31 * ((2 : ℚ) ^ 65 + 5 * (2 : ℚ) ^ 59))) + 33 / 4 < ((2 : ℚ) ^ 62) ^ 2 := by
        norm_num
      simp only [one_mul]; nlinarith
    · have hDj := aepsDGen_le_geom (i := i) (M_gs := (2 : ℚ) ^ 59) (M_row := (2 : ℚ) ^ 65) (j := j) (by positivity) (by positivity)
      have hY_le : ((291 : ℚ) / 128) ^ (i - j) ≤ ((291 : ℚ) / 128) ^ 32 :=
        pow_le_pow_right₀ hY_ge (by omega)
      have hA_le : ((50 : ℚ) / 37) ^ (i - 1) ≤ ((50 : ℚ) / 37) ^ 31 :=
        pow_le_pow_right₀ hA_ge (by omega)
      have hprod : ((50 : ℚ) / 37) ^ (i - 1) * aepsDGen i ((2 : ℚ) ^ 59) ((2 : ℚ) ^ 65) j ≤
          ((50 : ℚ) / 37) ^ 31 * (((291 : ℚ) / 128) ^ 32 * ((2 : ℚ) ^ 65 + 5 * (2 : ℚ) ^ 59)) := by
        have h1 := hDj.trans (mul_le_mul_of_nonneg_right hY_le (by positivity))
        exact mul_le_mul hA_le h1 (aepsDGen_nonneg (by positivity) (by positivity)) (by positivity)
      have hnum : 32 * ((50 : ℚ) / 37) ^ 31 * (((291 : ℚ) / 128) ^ 32 * ((2 : ℚ) ^ 65 + 5 * (2 : ℚ) ^ 59)) +
          9 * (2 : ℚ) ^ 59 ≤ (2 : ℚ) ^ 122 := by norm_num
      simp only [div_one, mul_one]; nlinarith
  · intro j hji; simpa using hlow j hji
  · intro j hji l hl; simpa using hratio j hji l hl

/-- Unconditional `a = 0`, `M_gs = 2^59`, `M_row = 2^65` certificate matching
`BlockLLL.SrRowCert` (`#578`: `C_lo : Nat → ℚ` with `C_lo j = (50/37)^j`, `W l = 1`,
and the exact geometric sum `(((50/37)^i - 1) / (13/37))`).
Requires ONLY `(1 : ℚ) ≤ gsSqQ B 0` (never `1 ≤ gsSqQ B j` for `j > 0`)! -/
theorem aeps_hwin_a0_uncond {k i : Nat} (B : Fin k → Fin k → Int)
    (hk33 : k ≤ 33) (hi : i < k)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59)
    (hrow_i : rowSqQ B i hi ≤ (2 : ℚ) ^ 65)
    (hgs0 : (1 : ℚ) ≤ gsSqQ B 0 (by omega))
    (hratio : ∀ j (hji : j < i), ∀ l (hl : l < j),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega)) :
    ∃ (W_min M_gs M_row : ℚ) (C_lo W D : Nat → ℚ),
      (∀ j, j < i → 0 ≤ C_lo j) ∧ 0 < W_min ∧ 0 ≤ M_gs ∧
      (∀ l, l < i → W_min ≤ W l) ∧ (∀ l, l < i → W l ≤ 1) ∧
      (∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs) ∧
      M_row ≤ D i ∧ rowSqQ B i hi ≤ M_row ∧
      (∀ j (hji : j < i),
        0 ≤ D (j + 1) ∧
        (291 : ℚ) / 128 * D (j + 1) + (99 : ℚ) / 16 * M_gs ≤ D j ∧
        (33 : ℚ) / 32 * (C_lo j * ((50 : ℚ) / 37) ^ (i - 1 - j) * D (j + 1)) + 33 / 4 < ((2 : ℚ) ^ 62) ^ 2 ∧
        ((((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37)) * (1 / W_min) * D j + 9 * (2 : ℚ) ^ 59 ≤ (2 : ℚ) ^ 125) ∧
      (∀ j (hji : j < i), (1 : ℚ) ≤ C_lo j * (gsSqQ B j (by omega) * W j)) ∧
      (∀ j (hji : j < i), ∀ l (hl : l < j),
        gsSqQ B l (by omega) * W l ≤ ((50 : ℚ) / 37) ^ (j - l) * (gsSqQ B j (by omega) * W j)) := by
  have hY_ge : (1 : ℚ) ≤ (291 : ℚ) / 128 := by norm_num
  have hA_ge : (1 : ℚ) ≤ (50 : ℚ) / 37 := by norm_num
  refine ⟨1, (2 : ℚ) ^ 59, (2 : ℚ) ^ 65,
    fun j => ((50 : ℚ) / 37) ^ j, fun _ => 1, aepsDGen i ((2 : ℚ) ^ 59) ((2 : ℚ) ^ 65),
    fun _ _ => by positivity, by norm_num, by positivity,
    fun _ _ => le_rfl, fun _ _ => le_rfl, hgs,
    by rw [aepsDGen_self], hrow_i, ?_, ?_, ?_⟩
  · intro j hji
    refine ⟨aepsDGen_nonneg (by positivity) (by positivity),
      aepsDGen_step (by positivity) hji, ?_, ?_⟩
    · have hDj1 := aepsDGen_le_geom (i := i) (M_gs := (2 : ℚ) ^ 59) (M_row := (2 : ℚ) ^ 65) (j := j + 1) (by positivity) (by positivity)
      have hY_le : ((291 : ℚ) / 128) ^ (i - (j + 1)) ≤ ((291 : ℚ) / 128) ^ 31 :=
        pow_le_pow_right₀ hY_ge (by omega)
      have hpow_eq : ((50 : ℚ) / 37) ^ j * ((50 : ℚ) / 37) ^ (i - 1 - j) = ((50 : ℚ) / 37) ^ (i - 1) := by
        rw [← pow_add, show j + (i - 1 - j) = i - 1 by omega]
      have hA_le : ((50 : ℚ) / 37) ^ (i - 1) ≤ ((50 : ℚ) / 37) ^ 31 :=
        pow_le_pow_right₀ hA_ge (by omega)
      have hprod : ((50 : ℚ) / 37) ^ (i - 1) * aepsDGen i ((2 : ℚ) ^ 59) ((2 : ℚ) ^ 65) (j + 1) ≤
          ((50 : ℚ) / 37) ^ 31 * (((291 : ℚ) / 128) ^ 31 * ((2 : ℚ) ^ 65 + 5 * (2 : ℚ) ^ 59)) := by
        have h1 := hDj1.trans (mul_le_mul_of_nonneg_right hY_le (by positivity))
        exact mul_le_mul hA_le h1 (aepsDGen_nonneg (by positivity) (by positivity)) (by positivity)
      have hnum : (33 : ℚ) / 32 * (((50 : ℚ) / 37) ^ 31 * (((291 : ℚ) / 128) ^ 31 * ((2 : ℚ) ^ 65 + 5 * (2 : ℚ) ^ 59))) + 33 / 4 < ((2 : ℚ) ^ 62) ^ 2 := by
        norm_num
      rw [hpow_eq]; nlinarith
    · have hDj := aepsDGen_le_geom (i := i) (M_gs := (2 : ℚ) ^ 59) (M_row := (2 : ℚ) ^ 65) (j := j) (by positivity) (by positivity)
      have hY_le : ((291 : ℚ) / 128) ^ (i - j) ≤ ((291 : ℚ) / 128) ^ 32 :=
        pow_le_pow_right₀ hY_ge (by omega)
      have hAi_le : ((50 : ℚ) / 37) ^ i ≤ ((50 : ℚ) / 37) ^ 32 :=
        pow_le_pow_right₀ hA_ge (by omega)
      have hAi_ge : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ i := one_le_pow₀ hA_ge
      have hgeo_le : (((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37) ≤
          (((50 : ℚ) / 37) ^ 32 - 1) / ((13 : ℚ) / 37) := by linarith
      have hgeo_nn : (0 : ℚ) ≤ (((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37) := by linarith
      have hprod : ((((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37)) * aepsDGen i ((2 : ℚ) ^ 59) ((2 : ℚ) ^ 65) j ≤
          ((((50 : ℚ) / 37) ^ 32 - 1) / ((13 : ℚ) / 37)) * (((291 : ℚ) / 128) ^ 32 * ((2 : ℚ) ^ 65 + 5 * (2 : ℚ) ^ 59)) := by
        have h1 := hDj.trans (mul_le_mul_of_nonneg_right hY_le (by positivity))
        exact mul_le_mul hgeo_le h1 (aepsDGen_nonneg (by positivity) (by positivity)) (by linarith)
      have hnum : ((((50 : ℚ) / 37) ^ 32 - 1) / ((13 : ℚ) / 37)) * (((291 : ℚ) / 128) ^ 32 * ((2 : ℚ) ^ 65 + 5 * (2 : ℚ) ^ 59)) +
          9 * (2 : ℚ) ^ 59 ≤ (2 : ℚ) ^ 125 := by norm_num
      simp only [div_one, mul_one]; nlinarith
  · intro j hji
    simp only [mul_one]
    by_cases hj0 : j = 0
    · subst hj0; simpa using hgs0
    · have h0j : 0 < j := by omega
      have hr := hratio j hji 0 h0j
      simp only [Nat.sub_zero] at hr
      exact hgs0.trans hr
  · intro j hji l hl; simpa using hratio j hji l hl

/-- Any row whose entries satisfy `|B r col| ≤ M` satisfies `rowSqQ B r ≤ k * M ^ 2`. -/
theorem rowSqQ_le_of_entry_bound {k r : Nat} (B : Fin k → Fin k → Int) (hr : r < k)
    {M : Nat} (hbnd : ∀ col : Fin k, (B ⟨r, hr⟩ col).natAbs ≤ M) :
    rowSqQ B r hr ≤ (k : ℚ) * (M : ℚ) ^ 2 := by
  rw [rowSqQ_eq_sum]
  calc ∑ col : Fin k, (B ⟨r, hr⟩ col : ℚ) ^ 2
      ≤ ∑ _col : Fin k, (M : ℚ) ^ 2 := Finset.sum_le_sum fun col _ => by
        have h : |(B ⟨r, hr⟩ col : ℚ)| ≤ (M : ℚ) := by
          have : |B ⟨r, hr⟩ col| ≤ (M : Int) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hbnd col
          exact_mod_cast this
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = (k : ℚ) * (M : ℚ) ^ 2 := by simp

end HermiteSVP.AepsBounds
