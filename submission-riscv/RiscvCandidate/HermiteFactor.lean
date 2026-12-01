import Challenge

/-!
The finite challenge's length target follows from the classical determinant
bound for LLL with Lovász parameter 77/96 and size-reduction parameter 1/2.
Here 1 / (77/96 - (1/2)^2) = 96/53.

This file proves the exact numerical conversion only. An algorithm certificate
must separately establish the LLL determinant inequality, lattice membership,
nonzeroness, machine execution, and the cycle bound.
-/

namespace HermiteSVP.RiscvCandidate

def hermiteExponent (n : Nat) : Nat := n * (n - 1) / 2

/-- Integer form of the usual LLL Hermite estimate for parameter 77/96. -/
def LLLLengthBound {n : Nat} (basis : Basis n) (vector : Vector n) : Prop :=
  (53 : Int) ^ hermiteExponent n * squaredNorm vector ^ n ≤
    (96 : Int) ^ hermiteExponent n * basis.det ^ 2

theorem finite_hermite_factor (n : Nat) (hn : 0 < n) (hmax : n ≤ 8) :
    (96 : Int) ^ hermiteExponent n ≤ (53 : Int) ^ hermiteExponent n * (n : Int) ^ n := by
  interval_cases n <;> norm_num [hermiteExponent]

theorem lengthBound_of_lll {n : Nat} (hn : 0 < n) (hmax : n ≤ 8)
    (basis : Basis n) (vector : Vector n)
    (hlll : LLLLengthBound basis vector) :
    LengthBound basis vector := by
  have factor := finite_hermite_factor n hn hmax
  have hnonneg : 0 ≤ basis.det ^ 2 := sq_nonneg _
  have factorTimes := mul_le_mul_of_nonneg_right factor hnonneg
  have hbound :
      (53 : Int) ^ hermiteExponent n * squaredNorm vector ^ n ≤
        (53 : Int) ^ hermiteExponent n * ((n : Int) ^ n * basis.det ^ 2) := by
    calc
      _ ≤ (96 : Int) ^ hermiteExponent n * basis.det ^ 2 := hlll
      _ ≤ ((53 : Int) ^ hermiteExponent n * (n : Int) ^ n) * basis.det ^ 2 :=
        factorTimes
      _ = _ := by ring
  exact (mul_le_mul_iff_right₀ (by positivity : (0 : Int) < 53 ^ hermiteExponent n)).mp hbound

/-- Six swaps reducing a positive potential by 77/96 each reduce it by at least
a factor of two. This avoids logarithmic rounding in a later iteration proof. -/
theorem six_swaps_halve : (77 : Nat) ^ 6 * 2 < 96 ^ 6 := by
  norm_num

end HermiteSVP.RiscvCandidate
