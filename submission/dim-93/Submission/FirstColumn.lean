import Challenge

namespace HermiteSVP.RiscvChallenge

/-- Sharp coprime-corner bound on the first column for `n ≤ 93` and `p ≤ 93`.
Write `M = 2^40 - 1` for the largest admissible entry magnitude. Either `n = 93`
and all `93` coordinates have magnitude exactly `M`, in which case `M ∣ det B` by
cofactor expansion along column `0` and hence `|det B|^(1/93) ≥ 4/3`; or some
coordinate is at most `M - 1`, giving `‖col_0‖² ≤ 112430101223953805061652576`. -/
theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 93)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 10603306145912877727525957 1000000000000 basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 40 := by
    have : 0 < p := by omega
    interval_cases p <;> decide
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  have hcoord (i : Fin n) : (column i).natAbs ≤ 1099511627775 := by
    have h := (entries i first).trans_le hpow
    change (column i).natAbs < 2 ^ 40 at h
    omega
  have hsq (i : Fin n) : column i ^ 2 ≤ (1099511627775 : Int) ^ 2 := by
    have hi : |column i| ≤ (1099511627775 : Int) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hcoord i
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hi _
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · unfold HermiteLengthBound
    by_cases hall : n = 93 ∧ ∀ i : Fin n, (column i).natAbs = 1099511627775
    · -- Every entry of column 0 is ±M, so M divides every cofactor term of det B.
      have hdvd_col (i : Fin n) : (1099511627775 : Int) ∣ basis i first := by
        have h1 : |basis i first| = 1099511627775 := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hall.2 i
        rcases (abs_eq (by decide : (0 : Int) ≤ 1099511627775)).mp h1 with hpos | hneg
        · exact ⟨1, by omega⟩
        · exact ⟨-1, by omega⟩
      have hdvd_det : (1099511627775 : Int) ∣ basis.det := by
        rw [Matrix.det_apply]
        refine Finset.dvd_sum fun σ _ => ?_
        have hprod : (1099511627775 : Int) ∣ ∏ i : Fin n, basis (σ i) i :=
          dvd_trans (hdvd_col (σ first)) (Finset.dvd_prod_of_mem _ (Finset.mem_univ first))
        obtain ⟨m, hm⟩ := hprod
        refine ⟨Equiv.Perm.sign σ • m, ?_⟩
        rw [hm, mul_smul_comm]
      obtain ⟨q, hq⟩ := hdvd_det
      have hqne : q ≠ 0 := by intro h; apply determinant; simp [hq, h]
      have hdet_ge : (1099511627775 : Int) ≤ |basis.det| := by
        rw [hq, abs_mul, abs_of_nonneg (by decide : (0 : Int) ≤ 1099511627775)]
        have h1 : (1 : Int) ≤ |q| := Int.one_le_abs hqne
        nlinarith
      have hdet_r : ((4 : ℝ) / (3 : ℝ)) ^ (93 : ℝ) ≤ |(basis.det : ℝ)| := by
        have h1 : (1099511627775 : ℝ) ≤ |(basis.det : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast hdet_ge
        have h3 : ((4 : ℝ) / (3 : ℝ)) ^ (93 : ℝ)
            = ((4 : ℝ) / (3 : ℝ)) ^ (93 : ℕ) := by
          rw [show (93 : ℝ) = ((93 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [h3]
        have h2 : ((4 : ℝ) / (3 : ℝ)) ^ (93 : ℕ) ≤ (1099511627775 : ℝ) := by norm_num
        exact h2.trans h1
      have hroot : (4 : ℝ) / (3 : ℝ) ≤ |(basis.det : ℝ)| ^ ((n : ℝ)⁻¹) := by
        have hcast : (n : ℝ) = (93 : ℝ) := by exact_mod_cast hall.1
        rw [hcast]
        calc ((4 : ℝ) / (3 : ℝ))
            = (((4 : ℝ) / (3 : ℝ)) ^ (93 : ℝ)) ^ ((93 : ℝ)⁻¹) := by
                rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ |(basis.det : ℝ)| ^ ((93 : ℝ)⁻¹) :=
                Real.rpow_le_rpow (by positivity) hdet_r (by positivity)
      have hnorm : squaredNorm column ≤ 93 * (1099511627775 : Int) ^ 2 := calc
        squaredNorm column ≤ ∑ _ : Fin n, (1099511627775 : Int) ^ 2 := Finset.sum_le_sum fun i _ => hsq i
        _ = (n : Int) * (1099511627775 : Int) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ 93 * (1099511627775 : Int) ^ 2 := by
            have : (n : Int) ≤ 93 := by exact_mod_cast (show n ≤ 93 by omega)
            nlinarith
      have hlen : Real.sqrt (squaredNorm column : ℝ) ≤
          (10603306145912877727525957 : ℝ) / (1000000000000 : ℝ) * ((4 : ℝ) / (3 : ℝ)) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hnr : (squaredNorm column : ℝ) ≤ (93 : ℝ) * (1099511627775 : ℝ) ^ 2 := by exact_mod_cast hnorm
        linarith [show (93 : ℝ) * (1099511627775 : ℝ) ^ 2 ≤
          ((10603306145912877727525957 : ℝ) / (1000000000000 : ℝ) * ((4 : ℝ) / (3 : ℝ))) ^ 2 by norm_num]
      exact hlen.trans (mul_le_mul_of_nonneg_left hroot (by positivity))
    · -- Some coordinate is strictly smaller, so the sharp squared-norm bound holds.
      have hnorm : squaredNorm column ≤ 112430101223953805061652576 := by
        by_cases hnfull : n = 93
        · have hex : ∃ i₀ : Fin n, (column i₀).natAbs ≤ 1099511627774 := by
            by_contra h
            push_neg at h
            exact hall ⟨hnfull, fun i => by have := hcoord i; have := h i; omega⟩
          obtain ⟨i₀, hi₀⟩ := hex
          have hsq₀ : column i₀ ^ 2 ≤ (1099511627774 : Int) ^ 2 := by
            have hi : |column i₀| ≤ (1099511627774 : Int) := by
              rw [← Int.natCast_natAbs]; exact_mod_cast hi₀
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hi _
          have hrest : ∑ i ∈ Finset.univ.erase i₀, column i ^ 2 ≤ (92 : Int) * (1099511627775 : Int) ^ 2 := calc
            ∑ i ∈ Finset.univ.erase i₀, column i ^ 2
                ≤ ∑ _ ∈ Finset.univ.erase i₀, (1099511627775 : Int) ^ 2 := Finset.sum_le_sum fun i _ => hsq i
            _ = ((Finset.univ.erase i₀).card : Int) * (1099511627775 : Int) ^ 2 := by
                simp only [Finset.sum_const, nsmul_eq_mul]
            _ = (92 : Int) * (1099511627775 : Int) ^ 2 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
                omega
          unfold squaredNorm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          omega
        · calc squaredNorm column
              ≤ ∑ _ : Fin n, (1099511627775 : Int) ^ 2 := Finset.sum_le_sum fun i _ => hsq i
            _ = (n : Int) * (1099511627775 : Int) ^ 2 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ (92 : Int) * (1099511627775 : Int) ^ 2 := by
                have : (n : Int) ≤ 92 := by exact_mod_cast (show n ≤ 92 by omega)
                nlinarith
            _ ≤ 112430101223953805061652576 := by omega
      have length : Real.sqrt (squaredNorm column : ℝ) ≤ (10603306145912877727525957 : ℝ) / (1000000000000 : ℝ) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hnr : (squaredNorm column : ℝ) ≤ (112430101223953805061652576 : ℝ) := by exact_mod_cast hnorm
        linarith [show (112430101223953805061652576 : ℝ) ≤ ((10603306145912877727525957 : ℝ) / (1000000000000 : ℝ)) ^ 2 by norm_num]
      have det1 : 1 ≤ |(basis.det : ℝ)| := by
        have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
      have detRoot := Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
      have step := mul_le_mul_of_nonneg_left detRoot
        (show (0 : ℝ) ≤ (10603306145912877727525957 : ℝ) / (1000000000000 : ℝ) by positivity)
      rw [mul_one] at step
      exact length.trans step

end HermiteSVP.RiscvChallenge
