import Challenge

namespace HermiteSVP.RiscvChallenge

/-- Each entry of the first column has magnitude at most `2^32 - 1`. A full-rank
integer basis has a nonzero first column and determinant of magnitude at least one. -/
theorem firstColumn_short {n : Nat} (hn : 0 < n) (basis : Basis n)
    (input : RiscvDimensionInput basis) :
    ScaledShortVector 4294967295 1 basis (fun i => basis i ⟨0, hn⟩) := by
  let first : Fin n := ⟨0, hn⟩
  let column : Vector n := fun i => basis i first
  change ScaledShortVector 4294967295 1 basis column
  obtain ⟨hdet, hentries⟩ := input
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    exact hdet (Matrix.det_eq_zero_of_column_eq_zero first (fun i => congrFun hzero i))
  · refine ⟨fun j => if j = first then 1 else 0, fun i => ?_⟩
    simp [column, mul_ite]
  · have hentry (i : Fin n) : column i ^ 2 ≤ (4294967295 : Int) ^ 2 := by
      have habs := hentries i first
      change (column i).natAbs < 4294967296 at habs
      have hbound : |column i| ≤ (4294967295 : Int) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast Nat.le_of_lt_succ habs
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hbound _
    have hnorm : squaredNorm column ≤ (4294967295 : Int) ^ 2 * n := by
      calc
        squaredNorm column ≤ ∑ _ : Fin n, (4294967295 : Int) ^ 2 :=
          Finset.sum_le_sum (fun i _ => hentry i)
        _ = _ := by simp [mul_comm]
    have hdetSq : 1 ≤ basis.det ^ 2 := by
      have := sq_pos_of_ne_zero hdet
      omega
    simp only [ScaledLengthBound, Nat.cast_one, one_pow, one_mul, Nat.cast_ofNat]
    calc
      squaredNorm column ^ n ≤ ((4294967295 : Int) ^ 2 * n) ^ n :=
        pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hnorm _
      _ = (4294967295 : Int) ^ (2 * n) * (n : Int) ^ n := by rw [mul_pow, pow_mul]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hdetSq

end HermiteSVP.RiscvChallenge
