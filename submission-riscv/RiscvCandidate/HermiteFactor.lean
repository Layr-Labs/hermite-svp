import Challenge

/-!
The finite challenge's length target follows from the classical determinant
bound for LLL with Lovász parameter 7/8 and size-reduction parameter 1/2.
Here 1 / (7/8 - (1/2)^2) = 8/5.

This file proves the exact numerical conversion only. An algorithm certificate
must separately establish the LLL determinant inequality, lattice membership,
nonzeroness, machine execution, and the cycle bound.
-/

namespace HermiteSVP.RiscvCandidate

def hermiteExponent (n : Nat) : Nat := n * (n - 1) / 2

/-- Integer form of the usual LLL Hermite estimate for parameter 7/8. -/
def LLLLengthBound {n : Nat} (basis : Basis n) (vector : Vector n) : Prop :=
  (5 : Int) ^ hermiteExponent n * squaredNorm vector ^ n ≤
    (8 : Int) ^ hermiteExponent n * basis.det ^ 2

theorem finite_hermite_factor (n : Nat) (hn : 0 < n) (hmax : n ≤ 8) :
    (8 : Int) ^ hermiteExponent n ≤ (5 : Int) ^ hermiteExponent n * (n : Int) ^ n := by
  interval_cases n <;> norm_num [hermiteExponent]

theorem lengthBound_of_lll {n : Nat} (hn : 0 < n) (hmax : n ≤ 8)
    (basis : Basis n) (vector : Vector n)
    (hlll : LLLLengthBound basis vector) :
    LengthBound basis vector := by
  have factor := finite_hermite_factor n hn hmax
  have hnonneg : 0 ≤ basis.det ^ 2 := sq_nonneg _
  have factorTimes := mul_le_mul_of_nonneg_right factor hnonneg
  have hbound :
      (5 : Int) ^ hermiteExponent n * squaredNorm vector ^ n ≤
        (5 : Int) ^ hermiteExponent n * ((n : Int) ^ n * basis.det ^ 2) := by
    calc
      _ ≤ (8 : Int) ^ hermiteExponent n * basis.det ^ 2 := hlll
      _ ≤ ((5 : Int) ^ hermiteExponent n * (n : Int) ^ n) * basis.det ^ 2 :=
        factorTimes
      _ = _ := by ring
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : Int) < 5 ^ hermiteExponent n)).mp hbound

/-- Six swaps reducing a positive potential by 7/8 each reduce it by at least
a factor of two. This avoids logarithmic rounding in a later iteration proof. -/
theorem six_swaps_halve : (7 : Nat) ^ 6 * 2 < 8 ^ 6 := by
  norm_num

end HermiteSVP.RiscvCandidate
