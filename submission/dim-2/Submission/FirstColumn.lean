import Challenge

namespace HermiteSVP.RiscvChallenge

/-- Exact rational length bound `88369882802 / 476743 ≈ 185361.67872837148` for the
first column of any eligible full-rank basis of dimension `1 ≤ k ≤ p ≤ 2`.

For `k = 1`, `‖col_0‖₂ = |det B|`, giving ratio `1`.
For `k = 2`, every entry satisfies `|B_{ij}| ≤ 131071 = 2^17 - 1`:
- If `|B_{00}| = 131071` and `|B_{10}| = 131071`, then `131071 ∣ det B` and `det B ≠ 0`,
  so `|det B| ≥ 131071` and `‖col_0‖₂² / |det B| ≤ 2 * 131071 = 262142`.
- Otherwise `‖col_0‖₂² ≤ 131071² + 131070² = 34358951941` and `|det B| ≥ 1`.
In both cases `476743² * ‖col_0‖₂² ≤ 88369882802² * |det B|`. -/
theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 2)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 88369882802 476743 basis (fun i => basis i ⟨0, hn⟩) := by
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
  · unfold HermiteLengthBound
    have hn_cases : n = 1 ∨ n = 2 := by omega
    rcases hn_cases with rfl | rfl
    · have hnorm : squaredNorm column = (basis 0 0) ^ 2 := by
        simp [squaredNorm, column, first]
      have hdet : basis.det = basis 0 0 := Matrix.det_fin_one basis
      rw [hnorm, hdet]
      simp only [Nat.cast_one, inv_one, Real.rpow_one, Int.cast_pow, Real.sqrt_sq_eq_abs]
      have hratio : (1 : ℝ) ≤ (88369882802 : ℝ) / (476743 : ℝ) := by norm_num
      have hnonneg : (0 : ℝ) ≤ |(basis 0 0 : ℝ)| := abs_nonneg _
      nlinarith
    · have hdet : basis.det = basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0 := Matrix.det_fin_two basis
      have hnorm : squaredNorm column = (basis 0 0) ^ 2 + (basis 1 0) ^ 2 := by
        simp [squaredNorm, column, first, Fin.sum_univ_two]
      have ha : (basis 0 0).natAbs ≤ 131071 := by
        have := entries 0 0; omega
      have hc : (basis 1 0).natAbs ≤ 131071 := by
        have := entries 1 0; omega
      have hdet_pos : (1 : Int) ≤ |basis.det| := by
        have : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
        rw [← Int.natCast_natAbs]; exact_mod_cast this
      have hint : (476743 : Int) ^ 2 * squaredNorm column ≤ (88369882802 : Int) ^ 2 * |basis.det| := by
        rw [hnorm]
        by_cases hboth : (basis 0 0).natAbs = 131071 ∧ (basis 1 0).natAbs = 131071
        · obtain ⟨ha1, hc1⟩ := hboth
          have hdiv : (131071 : Int) ∣ basis.det := by
            rw [hdet]
            have ha_dvd : (131071 : Int) ∣ basis 0 0 := by
              rcases Int.natAbs_eq (basis 0 0) with h | h <;> rw [h, ha1] <;> simp
            have hc_dvd : (131071 : Int) ∣ basis 1 0 := by
              rcases Int.natAbs_eq (basis 1 0) with h | h <;> rw [h, hc1] <;> simp
            exact dvd_sub (dvd_mul_of_dvd_left ha_dvd _) (dvd_mul_of_dvd_right hc_dvd _)
          have hdet_big : (131071 : Int) ≤ |basis.det| := by
            have h1 : (131071 : Int) ∣ |basis.det| := (dvd_abs _ _).mpr hdiv
            exact Int.le_of_dvd (by omega) h1
          have hsq_a : (basis 0 0) ^ 2 = 131071 ^ 2 := by
            rw [← sq_abs, ← Int.natCast_natAbs, ha1]; norm_num
          have hsq_c : (basis 1 0) ^ 2 = 131071 ^ 2 := by
            rw [← sq_abs, ← Int.natCast_natAbs, hc1]; norm_num
          rw [hsq_a, hsq_c]
          nlinarith
        · have hsq_le : (basis 0 0) ^ 2 + (basis 1 0) ^ 2 ≤ 34358951941 := by
            have h1 : (basis 0 0) ^ 2 = ((basis 0 0).natAbs : Int) ^ 2 := by
              rw [← sq_abs, ← Int.natCast_natAbs]
            have h2 : (basis 1 0) ^ 2 = ((basis 1 0).natAbs : Int) ^ 2 := by
              rw [← sq_abs, ← Int.natCast_natAbs]
            rw [h1, h2]
            have hlt : (basis 0 0).natAbs ≤ 131070 ∨ (basis 1 0).natAbs ≤ 131070 := by omega
            have ha' : ((basis 0 0).natAbs : Int) ≤ 131071 := by exact_mod_cast ha
            have hc' : ((basis 1 0).natAbs : Int) ≤ 131071 := by exact_mod_cast hc
            rcases hlt with h | h
            · have h' : ((basis 0 0).natAbs : Int) ≤ 131070 := by exact_mod_cast h
              nlinarith
            · have h' : ((basis 1 0).natAbs : Int) ≤ 131070 := by exact_mod_cast h
              nlinarith
          have hconst : (476743 : Int) ^ 2 * 34358951941 ≤ (88369882802 : Int) ^ 2 := by decide
          nlinarith
      have hreal : ((476743 : ℝ) ^ 2) * (squaredNorm column : ℝ) ≤
          ((88369882802 : ℝ) ^ 2) * |(basis.det : ℝ)| := by
        have h := (Int.cast_le (R := ℝ)).mpr hint
        simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_abs] at h
        exact h
      have hdiv_real : (squaredNorm column : ℝ) ≤
          ((88369882802 : ℝ) / (476743 : ℝ)) ^ 2 * |(basis.det : ℝ)| := by
        have hpos : (0 : ℝ) < (476743 : ℝ) ^ 2 := by positivity
        rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hpos]
        linarith
      have hrhs_nonneg : 0 ≤ (88369882802 : ℝ) / (476743 : ℝ) * |(basis.det : ℝ)| ^ ((2 : ℝ)⁻¹) := by
        positivity
      rw [Real.sqrt_le_iff]
      refine ⟨hrhs_nonneg, ?_⟩
      change (squaredNorm column : ℝ) ≤ ((88369882802 : ℝ) / (476743 : ℝ) * |(basis.det : ℝ)| ^ ((2 : ℝ)⁻¹)) ^ 2
      rw [mul_pow, ← Real.rpow_natCast (|(basis.det : ℝ)| ^ (2 : ℝ)⁻¹) 2,
          ← Real.rpow_mul (abs_nonneg _)]
      have hhalf : (2 : ℝ)⁻¹ * (2 : Nat) = 1 := by norm_num
      rw [hhalf, Real.rpow_one]
      exact hdiv_real

end HermiteSVP.RiscvChallenge
