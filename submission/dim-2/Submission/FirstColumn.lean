import Challenge

namespace HermiteSVP.RiscvChallenge

/-- `1738886² · (2 · 131071²) ≤ 322324057653²`, so
`322324057653 / 1738886 ≥ 131071 √2`. -/
theorem gamma_clears_column_norm :
    1738886 ^ 2 * (2 * 131071 ^ 2) ≤ 322324057653 ^ 2 := by
  decide

/-- Column 0 of a full-rank basis is a lattice vector. With entries below `2^17`
and rank at most 2 its Euclidean length is at most `131071 √2`. -/
theorem firstColumn_short {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 2)
    (basis : Basis k) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 322324057653 1738886 basis (fun i => basis i ⟨0, hk⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have width : riscvDimensionEntryBits p = 17 := by
    have : 0 < p := by omega
    interval_cases p <;> rfl
  rw [width] at entries
  let first : Fin k := ⟨0, hk⟩
  let column : Vector k := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin k) : column i ^ 2 ≤ (131071 : Int) ^ 2 := by
      have hnat : (column i).natAbs ≤ 131071 := by
        dsimp [column, first]
        have h := entries i ⟨0, hk⟩
        omega
      have hi : |column i| ≤ (131071 : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast hnat
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ 2 * (131071 : Int) ^ 2 := calc
      squaredNorm column ≤ ∑ _ : Fin k, (131071 : Int) ^ 2 :=
        Finset.sum_le_sum fun i _ => entry i
      _ = (k : Int) * 131071 ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ 2 * 131071 ^ 2 := by
        have hkInt : (k : Int) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
        exact mul_le_mul_of_nonneg_right hkInt (by positivity)
    have hsq : (squaredNorm column : ℝ) * (1738886 : ℝ) ^ 2 ≤ (322324057653 : ℝ) ^ 2 := by
      have hN : (squaredNorm column : ℝ) ≤ (2 * 131071 ^ 2 : ℝ) := by exact_mod_cast hnorm
      have hclear : (1738886 : ℝ) ^ 2 * (2 * 131071 ^ 2 : ℝ) ≤ (322324057653 : ℝ) ^ 2 := by
        exact_mod_cast gamma_clears_column_norm
      calc
        (squaredNorm column : ℝ) * (1738886 : ℝ) ^ 2
            ≤ (2 * 131071 ^ 2 : ℝ) * (1738886 : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hN (by positivity)
        _ = (1738886 : ℝ) ^ 2 * (2 * 131071 ^ 2 : ℝ) := by ring
        _ ≤ (322324057653 : ℝ) ^ 2 := hclear
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ (322324057653 : ℝ) / 1738886 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact hsq
    have detRoot : 1 ≤ |(basis.det : ℝ)| ^ ((k : ℝ)⁻¹) := by
      have dint : 1 ≤ basis.det.natAbs :=
        Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      have det1 : (1 : ℝ) ≤ |(basis.det : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast dint
      exact Real.one_le_rpow det1 (by positivity)
    unfold HermiteLengthBound
    calc
      Real.sqrt (squaredNorm column : ℝ) ≤ (322324057653 : ℝ) / 1738886 := length
      _ = (322324057653 : ℝ) / 1738886 * 1 := by ring
      _ ≤ (322324057653 : ℝ) / 1738886 * |(basis.det : ℝ)| ^ ((k : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left detRoot (by positivity)

end HermiteSVP.RiscvChallenge
