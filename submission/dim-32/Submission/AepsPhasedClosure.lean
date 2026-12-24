import Submission.BlockLLLDefs
import Submission.AepsBounds
import Submission.AepsScheduleBounds
import Submission.AepsOpClosure
import Submission.AepsWindowCerts
import Submission.Dim33Schedules

/-!
# Phased Schedule Closure Lemmas (`ops29..ops33`)

Pure-math companion to `BlockLLL`, `AepsBounds`, `AepsScheduleBounds`, `AepsOpClosure`,
`AepsWindowCerts`, and `Dim33Schedules` closing the remaining `SrRowCert` and `gsSqQ`
invariant obligations across all 5 concrete schedules `ops29..ops33` (zero edits to
`LLLBounds.lean` or `EnumCommon.lean`):

1. `aeps_hwin_a_gt_0_of_gap_gen` + instantiations:
   - `aeps_hwin_a_gt_0_ops32` (`M_gs = 2^55`, `M_row = 9 * 2^55`, `i ≤ 31`, gap `(50/37)^26`)
   - `aeps_hwin_a_gt_0_ops33` (`M_gs = 368 * 2^50`, `M_row = (17/2) * 368 * 2^50`, `i ≤ 30`, gap `(50/37)^22`)
   - `aeps_hwin_a_gt_0_i28` (`M_gs = 2^59`, `M_row = 9 * 2^59`, `i ≤ 28`, gap `(50/37)^28`)
2. `rowSwap_adj_max_gsSqQ_le`: every adjacent `99/100`-Lovász swap preserves any uniform upper bound
   `∀ t < k, gsSqQ B t ≤ M_hi`.
3. `primal_x_tail_sum_le`: for `p ≤ j < c ≤ k` on an LLL-reduced window `[p, c)`,
   `∑ t ∈ Finset.Ico j c, |(x t : ℚ)| ≤ (7 / 3) * (7 / 6) ^ (c - 1 - p) * (3 / 2) ^ (c - 1 - j)`.
4. `primal_euclid_row_srRowDirectCert`: discharges `SrRowDirectCert B i hik` for any untouched
   `PrimalEuclidInsert(p, c)` row `p < i < c` with `(c ≤ 31 ∧ c - p ≤ 14) ∨ (c ≤ 30 ∧ c - p ≤ 15)`.
5. `dual_euclid_gsSqQ_le_368_2p50`: tight `gsSqQ ≤ 368 * 2^50` after `DualBlockEnum(23, 33)` +
   `DualEuclidInsert(23, 33)` from `gsSqQ ≤ 33 * 2^50` and `dualSqNormQ ≤ 1 / gsSqQ B0 32`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.AepsPhasedClosure

open HermiteSVP.Gen HermiteSVP.DualBareiss HermiteSVP.DualBlockNorm
open HermiteSVP.EuclidInsert HermiteSVP.EuclidBridge HermiteSVP.EuclidGS
open HermiteSVP.AepsBounds HermiteSVP.AepsScheduleBounds HermiteSVP.AepsOpClosure
open HermiteSVP.AepsWindowCerts HermiteSVP.Dim33Schedules HermiteSVP.Compose

/-! ## 1. Parameterized `a > 0` Windowed `SrRowCert` Certificates -/

section WindowCertGen

/-- Parameterized windowed `SrRowCert` for `a ≤ i ≤ imax`, arbitrary `M_gs, M_row ≥ 0`,
and boundary gap exponent `gap`: given `1 ≤ gsSqQ B 0`, Lovász on `[0, a)` and `[a, i)`,
boundary ratio `≤ (50/37)^gap * (50/37)^(j - l)` across `a`, and the two numerical caps,
discharges `BlockLLL.SrRowCert B i hik`. -/
theorem aeps_hwin_a_gt_0_of_gap_gen {k a i imax gap : ℕ} (B : Fin k → Fin k → ℤ)
    {M_gs M_row : ℚ} (hM_gs : 0 ≤ M_gs) (hM_row : 0 ≤ M_row)
    (hi_le : i ≤ imax) (hik : i < k) (hai : a ≤ i) (himax_pos : 1 ≤ imax)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs)
    (hrow_i : rowSqQ B i hik ≤ M_row)
    (hgs0 : (1 : ℚ) ≤ gsSqQ B 0 (by omega))
    (hratio_lo : ∀ j (hja : j < a), ∀ l (hl : l < j),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega))
    (hratio_hi : ∀ j (haj : a ≤ j) (hji : j < i), ∀ l (hal : a ≤ l) (hlj : l < j),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega))
    (hbound : ∀ l (hla : l < a), ∀ j (haj : a ≤ j) (hji : j < i),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ gap * ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega))
    (hq_cap : (33 : ℚ) / 32 * (((50 : ℚ) / 37) ^ (imax - 1 + gap) *
        (((291 : ℚ) / 128) ^ (imax - 1) * (M_row + 5 * M_gs))) + 33 / 4 < ((2 : ℚ) ^ 62) ^ 2)
    (hrow_cap : ((((50 : ℚ) / 37) ^ imax - 1) / ((13 : ℚ) / 37)) * ((50 : ℚ) / 37) ^ gap *
        (((291 : ℚ) / 128) ^ imax * (M_row + 5 * M_gs)) + 9 * (2 : ℚ) ^ 59 ≤ (2 : ℚ) ^ 125) :
    SrRowCert B i hik := by
  left
  have hY_ge : (1 : ℚ) ≤ (291 : ℚ) / 128 := by norm_num
  have hA_ge : (1 : ℚ) ≤ (50 : ℚ) / 37 := by norm_num
  let W_min : ℚ := ((37 : ℚ) / 50) ^ gap
  let W : ℕ → ℚ := fun l => if l < a then W_min else 1
  let C_lo : ℕ → ℚ := fun j => ((50 : ℚ) / 37) ^ (j + gap)
  have hW_min_pos : 0 < W_min := by dsimp only [W_min]; positivity
  have hW_min_le1 : W_min ≤ 1 := by
    dsimp only [W_min]; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hcancel : ((50 : ℚ) / 37) ^ gap * W_min = 1 := by
    dsimp only [W_min]; rw [← mul_pow]; norm_num
  have hinv_W_min : 1 / W_min = ((50 : ℚ) / 37) ^ gap := by
    rw [div_eq_iff hW_min_pos.ne', hcancel]
  refine ⟨W_min, M_gs, M_row, C_lo, W, aepsDGen i M_gs M_row,
    fun _ _ => by dsimp only [C_lo]; positivity, hW_min_pos, hM_gs,
    fun l _ => by dsimp only [W]; split_ifs <;> [exact le_rfl; exact hW_min_le1],
    fun l _ => by dsimp only [W]; split_ifs <;> [exact hW_min_le1; exact le_rfl],
    hgs, by rw [aepsDGen_self], hrow_i, ?_, ?_, ?_⟩
  · intro j hji
    refine ⟨aepsDGen_nonneg hM_gs hM_row, aepsDGen_step hM_gs hji, ?_, ?_⟩
    · have hDj1 := aepsDGen_le_geom (i := i) (M_gs := M_gs) (M_row := M_row) (j := j + 1) hM_gs hM_row
      have hY_le : ((291 : ℚ) / 128) ^ (i - (j + 1)) ≤ ((291 : ℚ) / 128) ^ (imax - 1) :=
        pow_le_pow_right₀ hY_ge (by omega)
      have hpow_eq : C_lo j * ((50 : ℚ) / 37) ^ (i - 1 - j) = ((50 : ℚ) / 37) ^ (i - 1 + gap) := by
        dsimp only [C_lo]; rw [← pow_add, show j + gap + (i - 1 - j) = i - 1 + gap by omega]
      have hA_le : ((50 : ℚ) / 37) ^ (i - 1 + gap) ≤ ((50 : ℚ) / 37) ^ (imax - 1 + gap) :=
        pow_le_pow_right₀ hA_ge (by omega)
      have hprod : ((50 : ℚ) / 37) ^ (i - 1 + gap) * aepsDGen i M_gs M_row (j + 1) ≤
          ((50 : ℚ) / 37) ^ (imax - 1 + gap) * (((291 : ℚ) / 128) ^ (imax - 1) * (M_row + 5 * M_gs)) := by
        have h1 := hDj1.trans (mul_le_mul_of_nonneg_right hY_le (by linarith))
        exact mul_le_mul hA_le h1 (aepsDGen_nonneg hM_gs hM_row) (by positivity)
      rw [hpow_eq]; linarith
    · have hDj := aepsDGen_le_geom (i := i) (M_gs := M_gs) (M_row := M_row) (j := j) hM_gs hM_row
      have hY_le : ((291 : ℚ) / 128) ^ (i - j) ≤ ((291 : ℚ) / 128) ^ imax :=
        pow_le_pow_right₀ hY_ge (by omega)
      have hAi_le : ((50 : ℚ) / 37) ^ i ≤ ((50 : ℚ) / 37) ^ imax :=
        pow_le_pow_right₀ hA_ge hi_le
      have hAi_ge : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ i := one_le_pow₀ hA_ge
      have hgeo_le : (((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37) ≤
          (((50 : ℚ) / 37) ^ imax - 1) / ((13 : ℚ) / 37) := by linarith
      have hgeo_nn : (0 : ℚ) ≤ (((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37) := by linarith
      have hprod : ((((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37)) * aepsDGen i M_gs M_row j ≤
          ((((50 : ℚ) / 37) ^ imax - 1) / ((13 : ℚ) / 37)) * (((291 : ℚ) / 128) ^ imax * (M_row + 5 * M_gs)) := by
        have h1 := hDj.trans (mul_le_mul_of_nonneg_right hY_le (by linarith))
        exact mul_le_mul hgeo_le h1 (aepsDGen_nonneg hM_gs hM_row) (by linarith)
      rw [hinv_W_min]
      have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℚ) ≤ ((50 : ℚ) / 37) ^ gap)
      linarith
  · intro j hji
    dsimp only [C_lo, W]
    by_cases hja : j < a
    · rw [if_pos hja]
      have hcw : ((50 : ℚ) / 37) ^ (j + gap) * (gsSqQ B j (by omega) * W_min) =
          ((50 : ℚ) / 37) ^ j * gsSqQ B j (by omega) := by
        rw [pow_add]
        calc ((50 : ℚ) / 37) ^ j * ((50 : ℚ) / 37) ^ gap * (gsSqQ B j (by omega) * W_min)
            = ((50 : ℚ) / 37) ^ j * (((50 : ℚ) / 37) ^ gap * W_min) * gsSqQ B j (by omega) := by ring
          _ = ((50 : ℚ) / 37) ^ j * gsSqQ B j (by omega) := by rw [hcancel, mul_one]
      rw [hcw]
      by_cases hj0 : j = 0
      · subst hj0; simpa using hgs0
      · have hr := hratio_lo j hja 0 (by omega)
        simp only [Nat.sub_zero] at hr
        exact hgs0.trans hr
    · rw [if_neg hja, mul_one]
      have hpow : ((50 : ℚ) / 37) ^ (j + gap) = ((50 : ℚ) / 37) ^ gap * ((50 : ℚ) / 37) ^ j := by
        rw [pow_add, mul_comm]
      rw [hpow]
      by_cases ha0 : a = 0
      · have hgap : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ gap := one_le_pow₀ hA_ge
        by_cases hj0 : j = 0
        · subst hj0; simp only [pow_zero, mul_one]; nlinarith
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
        have hrew : ((50 : ℚ) / 37) ^ gap * ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega) * W_min =
            ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega) := by
          calc _ = (((50 : ℚ) / 37) ^ gap * W_min) * (((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega)) := by ring
            _ = ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega) := by rw [hcancel, one_mul]
        linarith
      · rw [if_neg hla, if_neg hja, mul_one, mul_one]
        exact hratio_hi j (by omega) hji l (by omega) hl

/-- Instantiation for `ops29..ops32` (`M_gs = 2^55`, `M_row = 9 * 2^55`, `i ≤ 31`, gap `(50/37)^30`). -/
theorem aeps_hwin_a_gt_0_ops32 {k a i : ℕ} (B : Fin k → Fin k → ℤ)
    (hi31 : i ≤ 31) (hik : i < k) (hai : a ≤ i)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 55)
    (hrow_i : rowSqQ B i hik ≤ 9 * (2 : ℚ) ^ 55)
    (hgs0 : (1 : ℚ) ≤ gsSqQ B 0 (by omega))
    (hratio_lo : ∀ j (hja : j < a), ∀ l (hl : l < j),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega))
    (hratio_hi : ∀ j (haj : a ≤ j) (hji : j < i), ∀ l (hal : a ≤ l) (hlj : l < j),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega))
    (hbound : ∀ l (hla : l < a), ∀ j (haj : a ≤ j) (hji : j < i),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ 30 * ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega)) :
    SrRowCert B i hik :=
  aeps_hwin_a_gt_0_of_gap_gen (imax := 31) (gap := 30) B (by positivity) (by positivity)
    hi31 hik hai (by decide) hgs hrow_i hgs0 hratio_lo hratio_hi hbound
    (by norm_num) (by norm_num)

/-- Instantiation for `ops33` (`M_gs = 368 * 2^50`, `M_row = (17/2) * 368 * 2^50`, `i ≤ 30`, gap `(50/37)^29`). -/
theorem aeps_hwin_a_gt_0_ops33 {k a i : ℕ} (B : Fin k → Fin k → ℤ)
    (hi30 : i ≤ 30) (hik : i < k) (hai : a ≤ i)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ 368 * (2 : ℚ) ^ 50)
    (hrow_i : rowSqQ B i hik ≤ (17 : ℚ) / 2 * (368 * (2 : ℚ) ^ 50))
    (hgs0 : (1 : ℚ) ≤ gsSqQ B 0 (by omega))
    (hratio_lo : ∀ j (hja : j < a), ∀ l (hl : l < j),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega))
    (hratio_hi : ∀ j (haj : a ≤ j) (hji : j < i), ∀ l (hal : a ≤ l) (hlj : l < j),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega))
    (hbound : ∀ l (hla : l < a), ∀ j (haj : a ≤ j) (hji : j < i),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ 29 * ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega)) :
    SrRowCert B i hik :=
  aeps_hwin_a_gt_0_of_gap_gen (imax := 30) (gap := 29) B (by positivity) (by positivity)
    hi30 hik hai (by decide) hgs hrow_i hgs0 hratio_lo hratio_hi hbound
    (by norm_num) (by norm_num)

/-- Instantiation for `i ≤ 28` (`M_gs = 2^59`, `M_row = 9 * 2^59`, gap `(50/37)^28`). -/
theorem aeps_hwin_a_gt_0_i28 {k a i : ℕ} (B : Fin k → Fin k → ℤ)
    (hi28 : i ≤ 28) (hik : i < k) (hai : a ≤ i)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59)
    (hrow_i : rowSqQ B i hik ≤ 9 * (2 : ℚ) ^ 59)
    (hgs0 : (1 : ℚ) ≤ gsSqQ B 0 (by omega))
    (hratio_lo : ∀ j (hja : j < a), ∀ l (hl : l < j),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega))
    (hratio_hi : ∀ j (haj : a ≤ j) (hji : j < i), ∀ l (hal : a ≤ l) (hlj : l < j),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega))
    (hbound : ∀ l (hla : l < a), ∀ j (haj : a ≤ j) (hji : j < i),
      gsSqQ B l (by omega) ≤ ((50 : ℚ) / 37) ^ 28 * ((50 : ℚ) / 37) ^ (j - l) * gsSqQ B j (by omega)) :
    SrRowCert B i hik :=
  aeps_hwin_a_gt_0_of_gap_gen (imax := 28) (gap := 28) B (by positivity) (by positivity)
    hi28 hik hai (by decide) hgs hrow_i hgs0 hratio_lo hratio_hi hbound
    (by norm_num) (by norm_num)

end WindowCertGen

/-! ## 2. Upper-Bound Preservation Under Adjacent Lovász Swaps -/

section SwapMaxPreserve

variable {k : ℕ}

/-- **Monotonicity of `max gsSqQ` under adjacent Lovász swaps:**
after `B' = rowSwap B ⟨i-1, _⟩ ⟨i, _⟩` when the `99/100`-Lovász condition fails at `i`,
every `gsSqQ B' t` (`t < k`) is bounded above by `M_hi` whenever `∀ t < k, gsSqQ B t ≤ M_hi`. -/
theorem rowSwap_adj_max_gsSqQ_le (B : Fin k → Fin k → ℤ)
    (hdet : (Matrix.of B).det ≠ 0)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i < k)
    (hfail : (100 : ℤ) * (bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1)) <
      (99 : ℤ) * bD (gramMat B) i ^ 2 - (100 : ℤ) * minorB (gramMat B) (i - 1) i (i - 1) ^ 2)
    {M_hi : ℚ} (hhi : ∀ t (ht : t < k), gsSqQ B t ht ≤ M_hi) :
    ∀ t (ht : t < k), gsSqQ (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hik⟩) t ht ≤ M_hi := by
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
    bD_rowSwap_adj_ne B hi1 hik (m := i - 1) (by omega) (by omega)
  have hge_im1 : gsSqQ B i hik ≤ gsSqQ B' (i - 1) (by omega) := by
    have h1 := gsSqQ_eq_bD_div B hdet hik
    have h2 := gsSqQ_eq_bD_div B' hdet' (by omega : i - 1 < k)
    let G := gramMat B
    have hsym : G.IsSymm := Matrix.IsSymm.ext fun a b => by simp [G, gramMat, mul_comm]
    have hd_im1_pos_Z : 0 < bD G (i - 1) := bD_gram_pos B hdet (by omega)
    have hstep := bareiss_step G (m := i - 1) (i := i) (j := i) (by omega) hik hik hd_im1_pos_Z.ne'
    rw [show i - 1 + 1 = i by omega, minorB_diag G hik, minorB_symm G hsym (i - 1) (i - 1) i,
        ← bD_rowSwap_adj_eq B hi1 hik] at hstep
    have hbd_ge_Z : bD (gramMat B) (i + 1) * bD (gramMat B) (i - 1) ≤
        bD (gramMat B') i * bD (gramMat B) i := by
      have hsq_nn : 0 ≤ minorB G (i - 1) i (i - 1) * minorB G (i - 1) i (i - 1) := mul_self_nonneg _
      nlinarith
    have hbd_ge : (bD (gramMat B) (i + 1) : ℚ) * (bD (gramMat B) (i - 1) : ℚ) ≤
        (bD (gramMat B') i : ℚ) * (bD (gramMat B) i : ℚ) := by exact_mod_cast hbd_ge_Z
    rw [h1, h2, show i - 1 + 1 = i by omega, hbD_im1, div_le_div_iff₀ hdi_pos hdm1_pos]
    linarith
  have hle_im1 : gsSqQ B' (i - 1) (by omega) ≤ gsSqQ B (i - 1) (by omega) := by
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
  have hle_i : gsSqQ B' i hik ≤ gsSqQ B (i - 1) (by omega) := by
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
    have hpos_i : 0 < gsSqQ B i hik := (bStar_props B hdet i hik).2.1
    have hpos_i' : 0 < gsSqQ B' i hik := (bStar_props B' hdet' i hik).2.1
    nlinarith
  intro t ht
  by_cases h1 : t = i - 1
  · subst t; exact hle_im1.trans (hhi (i - 1) (by omega))
  · by_cases h2 : t = i
    · subst t; exact hle_i.trans (hhi (i - 1) (by omega))
    · have heq : gsSqQ B' t ht = gsSqQ B t ht := by
        rw [gsSqQ_eq_bD_div B' hdet' ht, gsSqQ_eq_bD_div B hdet ht,
            bD_rowSwap_adj_ne B hi1 hik (m := t + 1) (by omega) (by omega),
            bD_rowSwap_adj_ne B hi1 hik (m := t) (by omega) (by omega)]
      rw [heq]; exact hhi t ht

end SwapMaxPreserve

/-! ## 3. Primal SVP Tail-L1 Bound & `SrRowDirectCert` for Untouched Euclid Rows -/

section PrimalTailCert

variable {k : ℕ}

/-- Tail-L1 bound on the primal SVP coordinate vector `x[j..c)` (`p ≤ j < c ≤ k`) on an LLL-reduced
window `[p, c)`:
`∑ t ∈ Finset.Ico j c, |(x t : ℚ)| ≤ (7 / 3) * (7 / 6) ^ (c - 1 - p) * (3 / 2) ^ (c - 1 - j)`. -/
theorem primal_x_tail_sum_le (B0 : Fin k → Fin k → ℤ) (hdet0 : (Matrix.of B0).det ≠ 0)
    {p j c : ℕ} (hpj : p ≤ j) (hjc : j < c) (hck : c ≤ k)
    (hμ : ∀ r s : ℕ, r < c → s < r → |muN B0 r s| ≤ (1 : ℚ) / 2)
    (hlov : ∀ m (hpm : p ≤ m) (hmc : m < c),
      gsSqQ B0 p (by omega) ≤ ((50 : ℚ) / 37) ^ (m - p) * gsSqQ B0 m (by omega))
    (x : ℕ → ℤ)
    (hpr : primalSqNormQ B0 p c x ≤ gsSqQ B0 p (by omega)) :
    ∑ t ∈ Finset.Ico j c, |(x t : ℚ)| ≤
      ((7 : ℚ) / 3) * ((7 : ℚ) / 6) ^ (c - 1 - p) * ((3 : ℚ) / 2) ^ (c - 1 - j) := by
  have hcoord : ∀ m ∈ Finset.Ico j c, |primalCoord B0 c x m| ≤ ((7 : ℚ) / 6) ^ (m - p) := by
    intro m hm
    have hjm : j ≤ m := (Finset.mem_Ico.mp hm).1
    have hmc : m < c := (Finset.mem_Ico.mp hm).2
    have hmk : m < k := lt_of_lt_of_le hmc hck
    have hpm : p ≤ m := le_trans hpj hjm
    have hm_pc : m ∈ Finset.Ico p c := Finset.mem_Ico.mpr ⟨hpm, hmc⟩
    have hterm : gsSqN B0 m * primalCoord B0 c x m ^ 2 ≤ primalSqNormQ B0 p c x :=
      Finset.single_le_sum (fun r hr =>
        mul_nonneg (gsSqN_pos B0 hdet0 (lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 hck)).le (sq_nonneg _)) hm_pc
    rw [← gsSqQ_eq_gsSqN B0 hmk] at hterm
    have hgs_pos : 0 < gsSqQ B0 m hmk := (bStar_props B0 hdet0 m hmk).2.1
    have hsq_50 : primalCoord B0 c x m ^ 2 ≤ ((50 : ℚ) / 37) ^ (m - p) := by
      have h1 : gsSqQ B0 m hmk * primalCoord B0 c x m ^ 2 ≤
          ((50 : ℚ) / 37) ^ (m - p) * gsSqQ B0 m hmk :=
        hterm.trans (hpr.trans (hlov m hpm hmc))
      nlinarith
    have hsq_49 : ((50 : ℚ) / 37) ^ (m - p) ≤ (((7 : ℚ) / 6) ^ (m - p)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num : (50 : ℚ) / 37 ≤ ((7 : ℚ) / 6) ^ 2) _
    have hsq_le : |primalCoord B0 c x m| ^ 2 ≤ (((7 : ℚ) / 6) ^ (m - p)) ^ 2 := by
      rw [sq_abs]; exact hsq_50.trans hsq_49
    by_contra hgt; push Not at hgt
    have hlt := pow_lt_pow_left₀ hgt (pow_nonneg (by norm_num) _) (by decide : 2 ≠ 0)
    linarith
  have hsum : ∑ t ∈ Finset.Ico j c, |(x t : ℚ)| ≤
      ((7 : ℚ) / 6) ^ (j - p) * ∑ r ∈ Finset.range (c - j), ((7 : ℚ) / 4) ^ r := by
    have h1 : ∑ t ∈ Finset.Ico j c, |(x t : ℚ)| ≤
        ∑ m ∈ Finset.Ico j c, ((3 : ℚ) / 2) ^ (m - j) * ((7 : ℚ) / 6) ^ (m - p) := by
      calc ∑ t ∈ Finset.Ico j c, |(x t : ℚ)|
          ≤ ∑ t ∈ Finset.Ico j c, ∑ m ∈ Finset.Ico t c, |gsVn B0 t m| * |primalCoord B0 c x m| := by
            refine Finset.sum_le_sum fun t ht => ?_
            have htc : t < c := (Finset.mem_Ico.mp ht).2
            rw [x_eq_sum_gsVn_primalCoord B0 htc hck x]
            calc |∑ m ∈ Finset.Ico t c, gsVn B0 t m * primalCoord B0 c x m|
                ≤ ∑ m ∈ Finset.Ico t c, |gsVn B0 t m * primalCoord B0 c x m| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ m ∈ Finset.Ico t c, |gsVn B0 t m| * |primalCoord B0 c x m| :=
                  Finset.sum_congr rfl fun m _ => abs_mul _ _
        _ = ∑ m ∈ Finset.Ico j c, ∑ t ∈ Finset.Ico j (m + 1), |gsVn B0 t m| * |primalCoord B0 c x m| := by
            refine Finset.sum_comm' fun t m => ?_
            simp only [Finset.mem_Ico]; omega
        _ = ∑ m ∈ Finset.Ico j c, (∑ t ∈ Finset.Ico j (m + 1), |gsVn B0 t m|) * |primalCoord B0 c x m| := by
            refine Finset.sum_congr rfl fun m _ => (Finset.sum_mul _ _ _).symm
        _ ≤ ∑ m ∈ Finset.Ico j c, ((3 : ℚ) / 2) ^ (m - j) * ((7 : ℚ) / 6) ^ (m - p) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hjm : j ≤ m := (Finset.mem_Ico.mp hm).1
            have hmc : m < c := (Finset.mem_Ico.mp hm).2
            exact mul_le_mul (sum_abs_gsVn_le_pow B0 hck hjm hmc hμ) (hcoord m hm)
              (abs_nonneg _) (pow_nonneg (by norm_num) _)
    have h2 : ∑ m ∈ Finset.Ico j c, ((3 : ℚ) / 2) ^ (m - j) * ((7 : ℚ) / 6) ^ (m - p) =
        ((7 : ℚ) / 6) ^ (j - p) * ∑ r ∈ Finset.range (c - j), ((7 : ℚ) / 4) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - j) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
      · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_Ico] at hm1 hm2; omega
      · intro r hr; simp only [Finset.mem_range] at hr
        exact ⟨j + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        have hjm : j ≤ m := (Finset.mem_Ico.mp hm).1
        rw [show m - p = (j - p) + (m - j) by omega, pow_add]
        have h74 : ((3 : ℚ) / 2) ^ (m - j) * ((7 : ℚ) / 6) ^ (m - j) = ((7 : ℚ) / 4) ^ (m - j) := by
          rw [← mul_pow]; norm_num
        calc ((3 : ℚ) / 2) ^ (m - j) * (((7 : ℚ) / 6) ^ (j - p) * ((7 : ℚ) / 6) ^ (m - j))
            = ((7 : ℚ) / 6) ^ (j - p) * (((3 : ℚ) / 2) ^ (m - j) * ((7 : ℚ) / 6) ^ (m - j)) := by ring
          _ = ((7 : ℚ) / 6) ^ (j - p) * ((7 : ℚ) / 4) ^ (m - j) := by rw [h74]
    exact h1.trans h2.le
  have hgeom : ∑ r ∈ Finset.range (c - j), ((7 : ℚ) / 4) ^ r ≤
      ((7 : ℚ) / 3) * ((7 : ℚ) / 4) ^ (c - 1 - j) := by
    have hmul := geom_sum_mul ((7 : ℚ) / 4) (c - j)
    have hpow : ((7 : ℚ) / 4) ^ (c - j) = ((7 : ℚ) / 4) * ((7 : ℚ) / 4) ^ (c - 1 - j) := by
      rw [show c - j = (c - 1 - j) + 1 by omega, pow_succ, mul_comm]
    linarith
  have hprod : ((7 : ℚ) / 6) ^ (j - p) * (((7 : ℚ) / 3) * ((7 : ℚ) / 4) ^ (c - 1 - j)) =
      ((7 : ℚ) / 3) * ((7 : ℚ) / 6) ^ (c - 1 - p) * ((3 : ℚ) / 2) ^ (c - 1 - j) := by
    have h74 : ((7 : ℚ) / 4) ^ (c - 1 - j) =
        ((7 : ℚ) / 6) ^ (c - 1 - j) * ((3 : ℚ) / 2) ^ (c - 1 - j) := by
      rw [← mul_pow]; norm_num
    rw [h74, show c - 1 - p = (j - p) + (c - 1 - j) by omega, pow_add]
    ring
  calc ∑ t ∈ Finset.Ico j c, |(x t : ℚ)|
      ≤ ((7 : ℚ) / 6) ^ (j - p) * ∑ r ∈ Finset.range (c - j), ((7 : ℚ) / 4) ^ r := hsum
    _ ≤ ((7 : ℚ) / 6) ^ (j - p) * (((7 : ℚ) / 3) * ((7 : ℚ) / 4) ^ (c - 1 - j)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = ((7 : ℚ) / 3) * ((7 : ℚ) / 6) ^ (c - 1 - p) * ((3 : ℚ) / 2) ^ (c - 1 - j) := hprod

/-- **Closed-form `SrRowDirectCertM` for untouched `PrimalEuclidInsert(p, c)` rows (`dim-32`):**
for ANY `p < i < c ≤ 32` with `c - p ≤ 16` and `∀ t < k, gsSqQ B t ≤ 2^53` (guaranteed by
`riscvDimensionEntryBits 32 = 24`), discharges `SrRowDirectCertM B i hik` unconditionally! -/
theorem primal_euclid_row_srRowDirectCertM (B : Fin k → Fin k → ℤ)
    {p i c : ℕ} (hpi : p < i) (hic : i < c) (hik : i < k)
    (hc32 : c ≤ 32) (hd16 : c - p ≤ 16)
    (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 53)
    {colL1 : ℚ} (hcol_nn : 0 ≤ colL1)
    (hcol_le : colL1 ≤ ((7 : ℚ) / 3) * ((7 : ℚ) / 6) ^ (c - 1 - p) * ((3 : ℚ) / 2) ^ (c - i))
    (hmu : ∀ l (hl : l < i),
      |gsMuQ B i l hik (by omega)| ≤ 2 * colL1 * ((7 : ℚ) / 6) ^ (c - p - 2 + (i - p))) :
    SrRowDirectCertM B i hik := by
  let M_mu : ℚ := 2 * colL1 * ((7 : ℚ) / 6) ^ (c - p - 2 + (i - p))
  have hM_nn : 0 ≤ M_mu := by dsimp only [M_mu]; positivity
  have hprod_le : ((3 : ℚ) / 2) ^ i * M_mu ≤
      ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ c * ((7 : ℚ) / 6) ^ (3 * (c - p) - 4) := by
    have h1 : ((3 : ℚ) / 2) ^ i * M_mu ≤
        ((3 : ℚ) / 2) ^ i * (2 * (((7 : ℚ) / 3) * ((7 : ℚ) / 6) ^ (c - 1 - p) * ((3 : ℚ) / 2) ^ (c - i)) *
          ((7 : ℚ) / 6) ^ (c - p - 2 + (i - p))) := by
      dsimp only [M_mu]
      have h2 := mul_le_mul_of_nonneg_left hcol_le (by norm_num : (0 : ℚ) ≤ 2)
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℚ) ≤ ((7 : ℚ) / 6) ^ (c - p - 2 + (i - p)))
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have heq : ((3 : ℚ) / 2) ^ i * (2 * (((7 : ℚ) / 3) * ((7 : ℚ) / 6) ^ (c - 1 - p) * ((3 : ℚ) / 2) ^ (c - i)) *
          ((7 : ℚ) / 6) ^ (c - p - 2 + (i - p))) =
        ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ c * ((7 : ℚ) / 6) ^ ((c - 1 - p) + (c - p - 2 + (i - p))) := by
      have h32 : ((3 : ℚ) / 2) ^ i * ((3 : ℚ) / 2) ^ (c - i) = ((3 : ℚ) / 2) ^ c := by
        rw [← pow_add, show i + (c - i) = c by omega]
      have h76 : ((7 : ℚ) / 6) ^ (c - 1 - p) * ((7 : ℚ) / 6) ^ (c - p - 2 + (i - p)) =
          ((7 : ℚ) / 6) ^ ((c - 1 - p) + (c - p - 2 + (i - p))) := (pow_add _ _ _).symm
      calc _ = ((14 : ℚ) / 3) * (((3 : ℚ) / 2) ^ i * ((3 : ℚ) / 2) ^ (c - i)) *
                (((7 : ℚ) / 6) ^ (c - 1 - p) * ((7 : ℚ) / 6) ^ (c - p - 2 + (i - p))) := by ring
        _ = _ := by rw [h32, h76]
    have hexp : ((7 : ℚ) / 6) ^ ((c - 1 - p) + (c - p - 2 + (i - p))) ≤
        ((7 : ℚ) / 6) ^ (3 * (c - p) - 4) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc ((3 : ℚ) / 2) ^ i * M_mu
        ≤ ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ c * ((7 : ℚ) / 6) ^ ((c - 1 - p) + (c - p - 2 + (i - p))) := by
          rw [← heq]; exact h1
      _ ≤ ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ c * ((7 : ℚ) / 6) ^ (3 * (c - p) - 4) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hval_le : ((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2) ≤
      ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ 32 * ((7 : ℚ) / 6) ^ 44 + ((3 : ℚ) / 2) ^ 31 * (1 / 2) := by
    have hsplit : ((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2) =
        ((3 : ℚ) / 2) ^ i * M_mu + ((3 : ℚ) / 2) ^ i * (1 / 2) := by ring
    rw [hsplit]
    have hhalf : ((3 : ℚ) / 2) ^ i * (1 / 2) ≤ ((3 : ℚ) / 2) ^ 31 * (1 / 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
    have h1 : ((3 : ℚ) / 2) ^ c ≤ ((3 : ℚ) / 2) ^ 32 := pow_le_pow_right₀ (by norm_num) hc32
    have h2 : ((7 : ℚ) / 6) ^ (3 * (c - p) - 4) ≤ ((7 : ℚ) / 6) ^ 44 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hmain : ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ c * ((7 : ℚ) / 6) ^ (3 * (c - p) - 4) ≤
        ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ 32 * ((7 : ℚ) / 6) ^ 44 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)
    linarith
  refine ⟨(2 : ℚ) ^ 53, M_mu, by positivity, hM_nn, hgs, hmu, ?_, ?_⟩
  · have hnum : ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ 32 * ((7 : ℚ) / 6) ^ 44 +
        ((3 : ℚ) / 2) ^ 31 * (1 / 2) < (2 : ℚ) ^ 60 := by norm_num
    linarith
  · have hiQ : (i : ℚ) ≤ 31 := by exact_mod_cast (by omega : i ≤ 31)
    have hsq := pow_le_pow_left₀ (by positivity) hval_le 2
    have hmul := mul_le_mul hiQ hsq (sq_nonneg _) (by norm_num)
    have hnum : (2 : ℚ) ^ 53 * (1 + 31 * (((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ 32 * ((7 : ℚ) / 6) ^ 44 +
        ((3 : ℚ) / 2) ^ 31 * (1 / 2)) ^ 2) ≤ (2 : ℚ) ^ 122 := by norm_num
    have hstep : (2 : ℚ) ^ 53 * (1 + (i : ℚ) * (((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2)) ^ 2) ≤
        (2 : ℚ) ^ 53 * (1 + 31 * (((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ 32 * ((7 : ℚ) / 6) ^ 44 +
          ((3 : ℚ) / 2) ^ 31 * (1 / 2)) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

/-- **Closed-form `SrRowDirectCert` for untouched `PrimalEuclidInsert(p, c)` rows:**
for any `p < i < c ≤ k` with `(c ≤ 31 ∧ c - p ≤ 14) ∨ (c ≤ 30 ∧ c - p ≤ 15)`,
if `|gsMuQ B i l| ≤ 2 * colL1 * (7/6)^(c - p - 2 + (i - p))` for all `l < i`, where
`colL1 ≤ (7/3) * (7/6)^(c - 1 - p) * (3/2)^(c - i)`, then `SrRowDirectCert B i hik` holds! -/
theorem primal_euclid_row_srRowDirectCert (B : Fin k → Fin k → ℤ)
    {p i c : ℕ} (hpi : p < i) (hic : i < c) (hik : i < k)
    (hwin_ok : (c ≤ 31 ∧ c - p ≤ 14) ∨ (c ≤ 30 ∧ c - p ≤ 15) ∨ (c ≤ 29 ∧ c - p ≤ 16))
    {colL1 : ℚ} (hcol_nn : 0 ≤ colL1)
    (hcol_le : colL1 ≤ ((7 : ℚ) / 3) * ((7 : ℚ) / 6) ^ (c - 1 - p) * ((3 : ℚ) / 2) ^ (c - i))
    (hmu : ∀ l (hl : l < i),
      |gsMuQ B i l hik (by omega)| ≤ 2 * colL1 * ((7 : ℚ) / 6) ^ (c - p - 2 + (i - p))) :
    SrRowDirectCert B i hik := by
  let M_mu : ℚ := 2 * colL1 * ((7 : ℚ) / 6) ^ (c - p - 2 + (i - p))
  have hM_nn : 0 ≤ M_mu := by dsimp only [M_mu]; positivity
  have hprod_le : ((3 : ℚ) / 2) ^ i * M_mu ≤
      ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ c * ((7 : ℚ) / 6) ^ (3 * (c - p) - 4) := by
    have h1 : ((3 : ℚ) / 2) ^ i * M_mu ≤
        ((3 : ℚ) / 2) ^ i * (2 * (((7 : ℚ) / 3) * ((7 : ℚ) / 6) ^ (c - 1 - p) * ((3 : ℚ) / 2) ^ (c - i)) *
          ((7 : ℚ) / 6) ^ (c - p - 2 + (i - p))) := by
      dsimp only [M_mu]
      have h2 := mul_le_mul_of_nonneg_left hcol_le (by norm_num : (0 : ℚ) ≤ 2)
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℚ) ≤ ((7 : ℚ) / 6) ^ (c - p - 2 + (i - p)))
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have heq : ((3 : ℚ) / 2) ^ i * (2 * (((7 : ℚ) / 3) * ((7 : ℚ) / 6) ^ (c - 1 - p) * ((3 : ℚ) / 2) ^ (c - i)) *
          ((7 : ℚ) / 6) ^ (c - p - 2 + (i - p))) =
        ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ c * ((7 : ℚ) / 6) ^ ((c - 1 - p) + (c - p - 2 + (i - p))) := by
      have h32 : ((3 : ℚ) / 2) ^ i * ((3 : ℚ) / 2) ^ (c - i) = ((3 : ℚ) / 2) ^ c := by
        rw [← pow_add, show i + (c - i) = c by omega]
      have h76 : ((7 : ℚ) / 6) ^ (c - 1 - p) * ((7 : ℚ) / 6) ^ (c - p - 2 + (i - p)) =
          ((7 : ℚ) / 6) ^ ((c - 1 - p) + (c - p - 2 + (i - p))) := (pow_add _ _ _).symm
      calc _ = ((14 : ℚ) / 3) * (((3 : ℚ) / 2) ^ i * ((3 : ℚ) / 2) ^ (c - i)) *
                (((7 : ℚ) / 6) ^ (c - 1 - p) * ((7 : ℚ) / 6) ^ (c - p - 2 + (i - p))) := by ring
        _ = _ := by rw [h32, h76]
    have hexp : ((7 : ℚ) / 6) ^ ((c - 1 - p) + (c - p - 2 + (i - p))) ≤
        ((7 : ℚ) / 6) ^ (3 * (c - p) - 4) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc ((3 : ℚ) / 2) ^ i * M_mu
        ≤ ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ c * ((7 : ℚ) / 6) ^ ((c - 1 - p) + (c - p - 2 + (i - p))) := by
          rw [← heq]; exact h1
      _ ≤ ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ c * ((7 : ℚ) / 6) ^ (3 * (c - p) - 4) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  have hval_le : ((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2) ≤
      ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ 29 * ((7 : ℚ) / 6) ^ 44 + ((3 : ℚ) / 2) ^ 30 * (1 / 2) := by
    have hsplit : ((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2) =
        ((3 : ℚ) / 2) ^ i * M_mu + ((3 : ℚ) / 2) ^ i * (1 / 2) := by ring
    rw [hsplit]
    have hhalf : ((3 : ℚ) / 2) ^ i * (1 / 2) ≤ ((3 : ℚ) / 2) ^ 30 * (1 / 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
    have hmain : ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ c * ((7 : ℚ) / 6) ^ (3 * (c - p) - 4) ≤
        ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ 29 * ((7 : ℚ) / 6) ^ 44 := by
      rcases hwin_ok with ⟨hc31, hd14⟩ | ⟨hc30, hd15⟩ | ⟨hc29, hd16⟩
      · have h1 : ((3 : ℚ) / 2) ^ c ≤ ((3 : ℚ) / 2) ^ 31 := pow_le_pow_right₀ (by norm_num) hc31
        have h2 : ((7 : ℚ) / 6) ^ (3 * (c - p) - 4) ≤ ((7 : ℚ) / 6) ^ 38 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h3 : ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ c * ((7 : ℚ) / 6) ^ (3 * (c - p) - 4) ≤
            ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ 31 * ((7 : ℚ) / 6) ^ 38 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)
        have hcmp : ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ 31 * ((7 : ℚ) / 6) ^ 38 ≤
            ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ 29 * ((7 : ℚ) / 6) ^ 44 := by norm_num
        exact h3.trans hcmp
      · have h1 : ((3 : ℚ) / 2) ^ c ≤ ((3 : ℚ) / 2) ^ 30 := pow_le_pow_right₀ (by norm_num) hc30
        have h2 : ((7 : ℚ) / 6) ^ (3 * (c - p) - 4) ≤ ((7 : ℚ) / 6) ^ 41 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h3 : ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ c * ((7 : ℚ) / 6) ^ (3 * (c - p) - 4) ≤
            ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ 30 * ((7 : ℚ) / 6) ^ 41 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)
        have hcmp : ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ 30 * ((7 : ℚ) / 6) ^ 41 ≤
            ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ 29 * ((7 : ℚ) / 6) ^ 44 := by norm_num
        exact h3.trans hcmp
      · have h1 : ((3 : ℚ) / 2) ^ c ≤ ((3 : ℚ) / 2) ^ 29 := pow_le_pow_right₀ (by norm_num) hc29
        have h2 : ((7 : ℚ) / 6) ^ (3 * (c - p) - 4) ≤ ((7 : ℚ) / 6) ^ 44 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)
    linarith
  refine ⟨M_mu, hM_nn, hmu, ?_, ?_⟩
  · have hnum : ((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ 29 * ((7 : ℚ) / 6) ^ 44 +
        ((3 : ℚ) / 2) ^ 30 * (1 / 2) < (2 : ℚ) ^ 60 := by norm_num
    linarith
  · have hiQ : (i : ℚ) ≤ 30 := by exact_mod_cast (by omega : i ≤ 30)
    have hsq := pow_le_pow_left₀ (by positivity) hval_le 2
    have hmul := mul_le_mul hiQ hsq (sq_nonneg _) (by norm_num)
    have hnum : (2 : ℚ) ^ 59 * (1 + 30 * (((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ 29 * ((7 : ℚ) / 6) ^ 44 +
        ((3 : ℚ) / 2) ^ 30 * (1 / 2)) ^ 2) ≤ (2 : ℚ) ^ 122 := by norm_num
    have hstep : (2 : ℚ) ^ 59 * (1 + (i : ℚ) * (((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2)) ^ 2) ≤
        (2 : ℚ) ^ 59 * (1 + 30 * (((14 : ℚ) / 3) * ((3 : ℚ) / 2) ^ 29 * ((7 : ℚ) / 6) ^ 44 +
          ((3 : ℚ) / 2) ^ 30 * (1 / 2)) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith

end PrimalTailCert

/-! ## 4. Tight `ops33` Post-Dual-SVP `gsSqQ ≤ 368 * 2^50` Bound -/

section DualGSBound

/-- Tight post-`DualBlockEnum(23, 33)` + `DualEuclidInsert(23, 33)` GS bound for `ops33`:
from `gsSqQ B0 t ≤ 33 * 2^50`, `99/100`-Lovász on `[23, 33)`, and
`dualSqNormQ B0 23 33 y ≤ 1 / gsSqQ B0 32`, every `gsSqQ B' t ≤ 368 * 2^50` (`t < 33`). -/
theorem dual_euclid_gsSqQ_le_368_2p50 (B0 B' : Fin 33 → Fin 33 → ℤ) (y : ℕ → ℤ)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hgs0 : ∀ t (ht : t < 33), gsSqQ B0 t ht ≤ 33 * (2 : ℚ) ^ 50)
    (hlov : ∀ l (h23l : 23 ≤ l) (hl32 : l < 32),
      gsSqQ B0 l (by omega) ≤ ((50 : ℚ) / 37) ^ (32 - l) * gsSqQ B0 32 (by decide))
    (hdual_le : dualSqNormQ B0 23 33 y ≤ 1 / gsSqQ B0 32 (by decide))
    (hc : IsDualEuclidChain 33 23 33 23 B0 B' y) :
    ∀ t (ht : t < 33), gsSqQ B' t ht ≤ 368 * (2 : ℚ) ^ 50 := by
  have hM0_pos : (0 : ℚ) < 33 * (2 : ℚ) ^ 50 := by positivity
  have hres := dual_euclid_gsSqQ_le B0 B' y hdet0 (by decide : 23 < 33) (le_refl 33) hM0_pos hgs0 hc
  have h32_pos : 0 < gsSqQ B0 32 (by decide) := (bStar_props B0 hdet0 32 (by decide)).2.1
  intro t ht
  by_cases hlt23 : t < 23
  · rw [hres.1 t ht (Or.inl hlt23)]
    exact (hgs0 t ht).trans (by norm_num)
  · by_cases ht32 : t = 32
    · subst ht32; exact hres.2.2.1.trans (by norm_num)
    · have ht1 : 23 ≤ t := by omega
      have ht2 : t < 32 := by omega
      have hle := hres.2.1 t ht ht1 ht2
      refine hle.trans (max_le (by norm_num) ?_)
      have hgs_t1_pos : 0 < gsSqQ B0 (t + 1) (by omega) := (bStar_props B0 hdet0 (t + 1) (by omega)).2.1
      have hratio_t1 : gsSqQ B0 (t + 1) (by omega) ≤ ((50 : ℚ) / 37) ^ 8 * gsSqQ B0 32 (by decide) := by
        by_cases ht31 : t + 1 = 32
        · have hcast : gsSqQ B0 (t + 1) (by omega) = gsSqQ B0 32 (by decide) := by
            congr 1
          rw [hcast]
          have h1 : (1 : ℚ) ≤ ((50 : ℚ) / 37) ^ 8 := by norm_num
          nlinarith
        · have hl := hlov (t + 1) (by omega) (by omega)
          have hpow : ((50 : ℚ) / 37) ^ (32 - (t + 1)) ≤ ((50 : ℚ) / 37) ^ 8 :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          exact hl.trans (mul_le_mul_of_nonneg_right hpow h32_pos.le)
      have hprod_le : gsSqQ B0 (t + 1) (by omega) * dualSqNormQ B0 23 33 y ≤ ((50 : ℚ) / 37) ^ 8 := by
        calc gsSqQ B0 (t + 1) (by omega) * dualSqNormQ B0 23 33 y
            ≤ gsSqQ B0 (t + 1) (by omega) * (1 / gsSqQ B0 32 (by decide)) :=
              mul_le_mul_of_nonneg_left hdual_le hgs_t1_pos.le
          _ ≤ (((50 : ℚ) / 37) ^ 8 * gsSqQ B0 32 (by decide)) * (1 / gsSqQ B0 32 (by decide)) :=
              mul_le_mul_of_nonneg_right hratio_t1 (by positivity)
          _ = ((50 : ℚ) / 37) ^ 8 := by field_simp [h32_pos.ne']
      have hnum : ((50 : ℚ) / 37) ^ 8 * (33 * (2 : ℚ) ^ 50) ≤ 368 * (2 : ℚ) ^ 50 := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hprod_le hM0_pos.le
      exact hmul.trans hnum

end DualGSBound

end HermiteSVP.AepsPhasedClosure
