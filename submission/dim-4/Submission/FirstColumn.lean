import Challenge

namespace HermiteSVP.RiscvChallenge

def sharpGammaNum : Nat := 183248442727
def sharpGammaDen : Nat := 699044

/-- Every eligible basis in dimensions `1..4` (`|B_{ij}| < 2^17`, `det B ≠ 0`) has
first column satisfying `‖b_0‖₂ ≤ (183248442727 / 699044) * |det B|^(1/n)`.
If all entries of `b_0` satisfy `|b_{i,0}| = 131071`, then `131071 ∣ det B`, giving
`|det B| ≥ 131071` and a far tighter ratio; otherwise `‖b_0‖₂² ≤ 3*131071² + 131070² = 68718166023`. -/
theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 4)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector sharpGammaNum sharpGammaDen basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have width : riscvDimensionEntryBits p = 17 := by
    have : 0 < p := by omega
    interval_cases p <;> rfl
  rw [width] at entries
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have hbound (i : Fin n) : |column i| ≤ 131071 := by
      have habs := entries i first
      change (column i).natAbs < 131072 at habs
      rw [← Int.natCast_natAbs]; exact_mod_cast Nat.lt_succ_iff.mp habs
    have hgamma_ge : (262141.5000014305 : ℝ) ≤ (sharpGammaNum : ℝ) / (sharpGammaDen : ℝ) := by
      unfold sharpGammaNum sharpGammaDen; norm_num
    by_cases hall : n = 4 ∧ ∀ i : Fin n, |column i| = 131071
    · rcases hall with ⟨hn4, hmax⟩
      -- Every entry of column 0 is divisible by 131071, hence 131071 ∣ det(basis)
      have hdvd : (131071 : Int) ∣ basis.det := by
        rw [Matrix.det_apply]
        refine Finset.dvd_sum fun σ _ => ?_
        have hfac : (131071 : Int) ∣ ∏ i : Fin n, basis (σ i) i := by
          have hmem : first ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ first
          rw [← Finset.mul_prod_erase _ _ hmem]
          refine dvd_mul_of_dvd_left ?_ _
          have h1 := hmax (σ first)
          rcases abs_eq (by decide : (0 : Int) ≤ 131071) |>.mp h1 with heq | heq
          · exact ⟨1, by dsimp [column] at heq; omega⟩
          · exact ⟨-1, by dsimp [column] at heq; omega⟩
        exact dvd_mul_of_dvd_right hfac _
      have hdet_ge : (131071 : ℝ) ≤ |(basis.det : ℝ)| := by
        rcases hdvd with ⟨q, hq⟩
        have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq; exact determinant hq
        have hq1 : 1 ≤ |q| := Int.one_le_abs hq0
        have habs_det : (131071 : Int) ≤ |basis.det| := by
          rw [hq, abs_mul, abs_of_pos (by decide : (0 : Int) < 131071)]
          nlinarith
        rw [← Int.cast_abs]; exact_mod_cast habs_det
      have hnorm : squaredNorm column ≤ 4 * 131071 ^ 2 := by
        have hsq (i : Fin n) : column i ^ 2 = 131071 ^ 2 := by
          rw [← sq_abs, hmax i]
        unfold squaredNorm
        simp [hsq, hn4]
      have hlen : Real.sqrt (squaredNorm column : ℝ) ≤ 262142 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast (le_trans hnorm (by decide))⟩
      have hroot : (10 : ℝ) ≤ |(basis.det : ℝ)| ^ ((n : ℝ)⁻¹) := by
        have h10 : (10 : ℝ) ^ (4 : ℝ) ≤ |(basis.det : ℝ)| := by
          have : (10 : ℝ) ^ (4 : ℝ) = 10000 := by norm_num
          linarith
        have hinv : ((n : ℝ)⁻¹) = (4 : ℝ)⁻¹ := by rw [hn4]; norm_num
        rw [hinv]
        calc (10 : ℝ) = ((10 : ℝ) ^ (4 : ℝ)) ^ ((4 : ℝ)⁻¹) := by
                rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ |(basis.det : ℝ)| ^ ((4 : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h10 (by positivity)
      unfold HermiteLengthBound
      have h1 : (262142 : ℝ) ≤ ((sharpGammaNum : ℝ) / (sharpGammaDen : ℝ)) * 10 := by
        unfold sharpGammaNum sharpGammaDen; norm_num
      have h2 : ((sharpGammaNum : ℝ) / (sharpGammaDen : ℝ)) * 10 ≤
          ((sharpGammaNum : ℝ) / (sharpGammaDen : ℝ)) * |(basis.det : ℝ)| ^ ((n : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hroot (by unfold sharpGammaNum sharpGammaDen; positivity)
      exact hlen.trans (h1.trans h2)
    · -- Either n ≤ 3 or some coordinate has |column i| ≤ 131070
      have hnorm : squaredNorm column ≤ 68718166023 := by
        have hsq_le (i : Fin n) : column i ^ 2 ≤ 131071 ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbound i) 2
        by_cases hn4 : n = 4
        · have hex : ∃ i : Fin n, |column i| ≤ 131070 := by
            by_contra h
            push_neg at h
            exact hall ⟨hn4, fun i => le_antisymm (hbound i) (by have := h i; omega)⟩
          rcases hex with ⟨i0, hi0⟩
          have hsq0 : column i0 ^ 2 ≤ 131070 ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hi0 2
          unfold squaredNorm
          have hrest : ∑ i ∈ Finset.univ.erase i0, column i ^ 2 ≤
              ∑ _ ∈ Finset.univ.erase i0, (131071 : Int) ^ 2 :=
            Finset.sum_le_sum fun i _ => hsq_le i
          have hcard : (Finset.univ.erase i0).card = 3 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]; omega
          simp only [Finset.sum_const, hcard, nsmul_eq_mul] at hrest
          norm_num at hrest
          linarith
        · have hn3 : n ≤ 3 := by omega
          calc squaredNorm column ≤ ∑ _ : Fin n, (131071 : Int) ^ 2 := Finset.sum_le_sum fun i _ => hsq_le i
            _ = (n : Int) * 131071 ^ 2 := by simp
            _ ≤ 3 * 131071 ^ 2 := by
                have : (n : Int) ≤ 3 := by exact_mod_cast hn3
                nlinarith
            _ ≤ 68718166023 := by decide
      have hgamma_sq : (68718166023 : ℝ) ≤ ((sharpGammaNum : ℝ) / (sharpGammaDen : ℝ)) ^ 2 := by
        unfold sharpGammaNum sharpGammaDen; norm_num
      have hlen : Real.sqrt (squaredNorm column : ℝ) ≤ (sharpGammaNum : ℝ) / (sharpGammaDen : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by unfold sharpGammaNum sharpGammaDen; positivity,
          le_trans (by exact_mod_cast hnorm) hgamma_sq⟩
      have det1 : 1 ≤ |(basis.det : ℝ)| := by
        have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
      have detRoot := Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
      unfold HermiteLengthBound
      exact hlen.trans (by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left detRoot (by unfold sharpGammaNum sharpGammaDen; positivity))

end HermiteSVP.RiscvChallenge
