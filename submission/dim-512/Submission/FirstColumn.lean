import Submission.Bounds
set_option maxRecDepth 4096

namespace HermiteSVP.RiscvChallenge

/-- Through cutoff 512, entries have magnitude below `2^144`. The first
column has norm below `sqrt 512 * 2^144 ≤ 2^149`, is nonzero by full rank,
and belongs to the column lattice. The nonzero integer determinant has
absolute value at least one. -/
theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 512)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector (2^149) 1 basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have width : riscvDimensionEntryBits p ≤ 144 := FirstColumn.entryBits_le hp
  have entries144 (i j : Fin n) : (basis i j).natAbs < 2^144 :=
    (entries i j).trans_le (Nat.pow_le_pow_right (by decide) width)
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin n) : column i ^ 2 ≤ ((2^144) : Int) ^ 2 := by
      have habs := entries144 i first
      change (column i).natAbs < (2^144) at habs
      have hi : |column i| ≤ ((2^144) : Int) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast habs.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ (2^149) ^ 2 := calc
      squaredNorm column ≤ ∑ _ : Fin n, ((2^144) : Int) ^ 2 := Finset.sum_le_sum fun i _ => entry i
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : (n : Int) ≤ 512 := by exact_mod_cast (show n ≤ 512 by omega)
        nlinarith
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ (2^149) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast hnorm⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, div_one]
    exact length.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left detRoot (by positivity : (0 : ℝ) ≤ (2^149)))

end HermiteSVP.RiscvChallenge
