import Challenge
import Submission.Input

namespace HermiteSVP.RiscvChallenge

/-- Every basis through dimension 16 has at most 16 rows with entries of magnitude
strictly below 2^20 (at most 1048575). Its first column is nonzero by full rank
and has Euclidean norm at most √16 · 1048575 = 4194300 ≤ 4194300 · |det B|^(1/n). -/
theorem firstColumn_short {p n : Nat} (hn : 0 < n) (hpn : n ≤ p) (hp : p ≤ 16)
    (basis : Basis n) (input : RiscvDimensionInput p basis) :
    HermiteShortVector 4194300 1 basis (fun i => basis i ⟨0, hn⟩) := by
  obtain ⟨determinant, entries⟩ := input
  have hbits : riscvDimensionEntryBits p ≤ 20 := FastCopy16.entryBits_le hp
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact determinant (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [first, mul_ite]
  · have entry (i : Fin n) : column i ^ 2 ≤ (1048575 : Int) ^ 2 := by
      have habs := entries i first
      have hlt : (column i).natAbs < 2 ^ 20 := lt_of_lt_of_le habs (Nat.pow_le_pow_right (by decide) hbits)
      have hle : (column i).natAbs ≤ 1048575 := by omega
      have hi : |column i| ≤ (1048575 : Int) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hle
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hi _
    have hnorm : squaredNorm column ≤ (4194300 : Int) ^ 2 := calc
      squaredNorm column ≤ ∑ _ : Fin n, (1048575 : Int) ^ 2 := Finset.sum_le_sum fun i _ => entry i
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : (n : Int) ≤ 16 := by exact_mod_cast (show n ≤ 16 by omega)
        nlinarith
    have length : Real.sqrt (squaredNorm column : ℝ) ≤ 4194300 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by exact_mod_cast hnorm⟩
    have det1 : 1 ≤ |(basis.det : ℝ)| := by
      have dint : 1 ≤ basis.det.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr determinant)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast dint
    have detRoot := Real.one_le_rpow det1 (show 0 ≤ (n : ℝ)⁻¹ by positivity)
    unfold HermiteLengthBound
    norm_num only [Nat.cast_ofNat, div_one]
    exact length.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left detRoot (by norm_num : (0 : ℝ) ≤ 4194300))

end HermiteSVP.RiscvChallenge
