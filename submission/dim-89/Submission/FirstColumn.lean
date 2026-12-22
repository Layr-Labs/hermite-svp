import Challenge

namespace HermiteSVP.RiscvChallenge

/-- Sharp coprime-corner bound on the first column for `n ≤ 89` and `p ≤ 89`.
Write `M = 2^39 - 1` for the largest admissible entry magnitude. Either `n = 89`
and all `89` coordinates have magnitude exactly `M`, in which case `M ∣ det B` by
cofactor expansion along column `0` and hence `|det B|^(1/89) ≥ 4/3`; or some
coordinate is at most `M - 1`, giving `‖col_0‖² ≤ 26898599486326543090712668`. -/
theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 89)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 5186385975448273854657696 1000000000000 basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 39 := by
    have : 0 < p := by omega
    interval_cases p <;> decide
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  have hcoord (i : Fin n) : (column i).natAbs ≤ 549755813887 := by
    have h := (entries i first).trans_le hpow
    change (column i).natAbs < 2 ^ 39 at h
    omega
  have hsq (i : Fin n) : column i ^ 2 ≤ (549755813887 : Int) ^ 2 := by
    have hi : |column i| ≤ (549755813887 : Int) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hcoord i
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi _
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · unfold HermiteLengthBound
    by_cases hall : n = 89 ∧ ∀ i : Fin n, (column i).natAbs = 549755813887
    · -- Every entry of column 0 is ±M, so M divides every cofactor term of det B.
      have hdvd_col (i : Fin n) : (549755813887 : Int) ∣ basis i first := by
        have h1 : |basis i first| = 549755813887 := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hall.2 i
        rcases (abs_eq (by decide : (0 : Int) ≤ 549755813887)).mp h1 with hpos | hneg
        · exact ⟨1, by omega⟩
        · exact ⟨-1, by omega⟩
      have hdvd_det : (549755813887 : Int) ∣ basis.det := by
        rw [Matrix.det_apply]
        refine Finset.dvd_sum fun σ _ => ?_
        have hprod : (549755813887 : Int) ∣ ∏ i : Fin n, basis (σ i) i :=
          dvd_trans (hdvd_col (σ first)) (Finset.dvd_prod_of_mem _ (Finset.mem_univ first))
        obtain ⟨m, hm⟩ := hprod
        refine ⟨Equiv.Perm.sign σ • m, ?_⟩
        rw [hm, mul_smul_comm]
      obtain ⟨q, hq⟩ := hdvd_det
      have hqne : q ≠ 0 := by intro h; apply determinant; simp [hq, h]
      have hdet_ge : (549755813887 : Int) ≤ |basis.det| := by
        rw [hq, abs_mul, abs_of_nonneg (by decide : (0 : Int) ≤ 549755813887)]
        have h1 : (1 : Int) ≤ |q| := Int.one_le_abs hqne
        nlinarith
      have hdet_r : ((4 : ℝ) / (3 : ℝ)) ^ (89 : ℝ) ≤ |(basis.det : ℝ)| := by
        have h1 : (549755813887 : ℝ) ≤ |(basis.det : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast hdet_ge
        have h3 : ((4 : ℝ) / (3 : ℝ)) ^ (89 : ℝ)
            = ((4 : ℝ) / (3 : ℝ)) ^ (89 : ℕ) := by
          rw [show (89 : ℝ) = ((89 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [h3]
        have h2 : ((4 : ℝ) / (3 : ℝ)) ^ (89 : ℕ) ≤ (549755813887 : ℝ) := by norm_num
        exact h2.trans h1
      have hroot : (4 : ℝ) / (3 : ℝ) ≤ |(basis.det : ℝ)| ^ ((n : ℝ)⁻¹) := by
        have hcast : (n : ℝ) = (89 : ℝ) := by exact_mod_cast hall.1
        rw [hcast]
        calc ((4 : ℝ) / (3 : ℝ))
            = (((4 : ℝ) / (3 : ℝ)) ^ (89 : ℝ)) ^ ((89 : ℝ)⁻¹) := by
                rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ |(basis.det : ℝ)| ^ ((89 : ℝ)⁻¹) :=
                Real.rpow_le_rpow (by positivity) hdet_r (by positivity)
      have hnorm : squaredNorm column ≤ 89 * (549755813887 : Int) ^ 2 := calc
        squaredNorm column ≤ ∑ _ : Fin n, (549755813887 : Int) ^ 2 := Finset.sum_le_sum fun i _ => hsq i
        _ = (n : Int) * (549755813887 : Int) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ 89 * (549755813887 : Int) ^ 2 := by
            have : (n : Int) ≤ 89 := by exact_mod_cast (show n ≤ 89 by omega)
            nlinarith
      have hlen : Real.sqrt (squaredNorm column : ℝ) ≤
          (5186385975448273854657696 : ℝ) / (1000000000000 : ℝ) * ((4 : ℝ) / (3 : ℝ)) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hnr : (squaredNorm column : ℝ) ≤ (89 : ℝ) * (549755813887 : ℝ) ^ 2 := by exact_mod_cast hnorm
        linarith [show (89 : ℝ) * (549755813887 : ℝ) ^ 2 ≤
          ((5186385975448273854657696 : ℝ) / (1000000000000 : ℝ) * ((4 : ℝ) / (3 : ℝ))) ^ 2 by norm_num]
      exact hlen.trans (mul_le_mul_of_nonneg_left hroot (by positivity))
    · -- Some coordinate is strictly smaller, so the sharp squared-norm bound holds.
      have hnorm : squaredNorm column ≤ 26898599486326543090712668 := by
        by_cases hnfull : n = 89
        · have hex : ∃ i₀ : Fin n, (column i₀).natAbs ≤ 549755813886 := by
            by_contra h
            push_neg at h
            exact hall ⟨hnfull, fun i => by have := hcoord i; have := h i; omega⟩
          obtain ⟨i₀, hi₀⟩ := hex
          have hsq₀ : column i₀ ^ 2 ≤ (549755813886 : Int) ^ 2 := by
            have hi : |column i₀| ≤ (549755813886 : Int) := by
              rw [← Int.natCast_natAbs]; exact_mod_cast hi₀
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hi _
          have hrest : ∑ i ∈ Finset.univ.erase i₀, column i ^ 2 ≤ (88 : Int) * (549755813887 : Int) ^ 2 := calc
            ∑ i ∈ Finset.univ.erase i₀, column i ^ 2
                ≤ ∑ _ ∈ Finset.univ.erase i₀, (549755813887 : Int) ^ 2 := Finset.sum_le_sum fun i _ => hsq i
            _ = ((Finset.univ.erase i₀).card : Int) * (549755813887 : Int) ^ 2 := by
                simp only [Finset.sum_const, nsmul_eq_mul]
            _ = (88 : Int) * (549755813887 : Int) ^ 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
                omega
          unfold squaredNorm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          omega
        · calc squaredNorm column
              ≤ ∑ _ : Fin n, (549755813887 : Int) ^ 2 := Finset.sum_le_sum fun i _ => hsq i
            _ = (n : Int) * (549755813887 : Int) ^ 2 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ (88 : Int) * (549755813887 : Int) ^ 2 := by
                have : (n : Int) ≤ 88 := by exact_mod_cast (show n ≤ 88 by omega)
                nlinarith
            _ ≤ 26898599486326543090712668 := by omega
      have length : Real.sqrt (squaredNorm column : ℝ) ≤ (5186385975448273854657696 : ℝ) / (1000000000000 : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hnr : (squaredNorm column : ℝ) ≤ (26898599486326543090712668 : ℝ) := by exact_mod_cast hnorm
        linarith [show (26898599486326543090712668 : ℝ) ≤ ((5186385975448273854657696 : ℝ) / (1000000000000 : ℝ)) ^ 2 by norm_num]
      have det1 : 1 ≤ |(basis.det : ℝ)| := by
        have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
      have detRoot := Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
      have step := mul_le_mul_of_nonneg_left detRoot
        (show (0 : ℝ) ≤ (5186385975448273854657696 : ℝ) / (1000000000000 : ℝ) by positivity)
      rw [mul_one] at step
      exact length.trans step

end HermiteSVP.RiscvChallenge
