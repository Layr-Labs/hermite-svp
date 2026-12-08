import Challenge

/-! Equivalences between the integer and Euclidean Hermite-SVP length bounds. -/

namespace HermiteSVP

@[simp] theorem scaledLengthBound_one_iff {n : Nat} (basis : Basis n) (vector : Vector n) :
    ScaledLengthBound 1 1 basis vector ↔ LengthBound basis vector := by
  simp [ScaledLengthBound, LengthBound]

/-- The exact integer inequality is equivalent to the usual Euclidean length bound
for every positive dimension and positive denominator. -/
theorem scaledLengthBound_iff {n : Nat} (hn : 0 < n) (a b : Nat) (hb : 0 < b)
    (basis : Basis n) (vector : Vector n) :
    ScaledLengthBound a b basis vector ↔
      Real.sqrt (squaredNorm vector : Real) ≤ (a : Real) / (b : Real) * Real.sqrt (n : Real) *
        (|basis.det| : Real) ^ ((n : Real)⁻¹) := by
  have hnorm : 0 ≤ squaredNorm vector := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnormReal : 0 ≤ (squaredNorm vector : Real) := by exact_mod_cast hnorm
  have hroot := Real.rpow_nonneg (abs_nonneg (basis.det : Real)) ((n : Real)⁻¹)
  have cast_iff : ScaledLengthBound a b basis vector ↔
      (b : Real) ^ (2 * n) * (squaredNorm vector : Real) ^ n ≤
      (a : Real) ^ (2 * n) * (n : Real) ^ n * (|basis.det| : Real) ^ 2 := by
    unfold ScaledLengthBound
    rw [sq_abs]
    norm_cast
  have lhs : ((b : Real) * Real.sqrt (squaredNorm vector : Real)) ^ (2 * n) =
      (b : Real) ^ (2 * n) * (squaredNorm vector : Real) ^ n := by
    rw [mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt hnormReal]
  have rhs : ((a : Real) * Real.sqrt (n : Real) * (|basis.det| : Real) ^ ((n : Real)⁻¹)) ^ (2 * n) =
      (a : Real) ^ (2 * n) * (n : Real) ^ n * (|basis.det| : Real) ^ 2 := by
    rw [mul_pow, mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg n),
      Nat.mul_comm 2 n, pow_mul ((|basis.det| : Real) ^ ((n : Real)⁻¹)),
      Real.rpow_inv_natCast_pow (abs_nonneg _) (Nat.ne_of_gt hn)]
  rw [cast_iff, ← lhs, ← rhs, pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega),
    div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hb), mul_comm (Real.sqrt _)]

/-- A checked bridge to the usual Euclidean formula. The left square root is
`sqrt (sum_i v_i²)`, the Euclidean length of the integer vector. -/
theorem lengthBound_iff {n : Nat} (hn : 0 < n)
    (basis : Basis n) (vector : Vector n) :
    LengthBound basis vector ↔
      Real.sqrt (squaredNorm vector : Real) ≤ Real.sqrt (n : Real) *
        (|basis.det| : Real) ^ ((n : Real)⁻¹) := by
  simpa using scaledLengthBound_iff hn 1 1 (by decide) basis vector

end HermiteSVP
