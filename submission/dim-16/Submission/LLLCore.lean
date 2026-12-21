import Submission.Vendor.HexLLLTheory.Reduction

/-!
Pure exact integer LLL at the delta = 99/100.
This is the mathematical algorithm used by the RISC-V refinement; its correctness
alone does not assert a cycle bound, a storage bound, or a machine certificate.
The native state and every update retain the pinned Hex implementation.
-/

namespace HermiteSVP.Lll.Core

abbrev State (n m : Nat) := Hex.Internal.LLLState n m

def delta : Rat := 999 / 1000

/-- Build the integer Gram-determinant/scaled-coefficient state. -/
def initial {n m : Nat} (basis : Hex.Matrix Int n m) : State n m :=
  Hex.Internal.LLLState.ofBasis basis

/-- Pure total integer LLL. Fuel is a termination witness, not a machine budget. -/
def reduce {n m : Nat} (basis : Hex.Matrix Int n m) (positive : 1 ≤ n) :
    Hex.Matrix Int n m :=
  Hex.lllNative basis delta (by norm_num [delta]) (by norm_num [delta]) positive

theorem initial_valid {n m : Nat} (basis : Hex.Matrix Int n m) :
    (initial basis).Valid :=
  HexLLLTheory.LLLState.ofBasis_valid basis

theorem reduce_reduced {n m : Nat} (basis : Hex.Matrix Int n m) (positive : 1 ≤ n)
    (independent : basis.independent) :
    Hex.isLLLReduced (reduce basis positive) (999 / 1000) (1 / 2) :=
  Hex.lllNative_isLLLReduced basis delta (by norm_num [delta]) (by norm_num [delta]) positive independent

theorem reduce_lattice {n m : Nat} (basis : Hex.Matrix Int n m) (positive : 1 ≤ n)
    (vector : Vector Int m) :
    Hex.Matrix.memLattice (reduce basis positive) vector ↔ Hex.Matrix.memLattice basis vector :=
  Hex.lllNative_memLattice_iff basis delta (by norm_num [delta]) (by norm_num [delta]) positive vector

theorem reduce_independent {n m : Nat} (basis : Hex.Matrix Int n m) (positive : 1 ≤ n)
    (independent : basis.independent) : (reduce basis positive).independent :=
  Hex.lllNative_independent basis delta (by norm_num [delta]) (by norm_num [delta]) positive independent

/-- Standard LLL approximation guarantee against any nonzero lattice vector.
The machine refinement also needs a determinant-relative theorem. -/
theorem reduce_short_vector {n m : Nat} (basis : Hex.Matrix Int n m) (positive : 1 ≤ n)
    (independent : basis.independent) {vector : Vector Int m}
    (member : Hex.Matrix.memLattice basis vector) (nonzero : vector ≠ 0) :
    ((((reduce basis positive).row ⟨0, by omega⟩).normSq : Int) : Rat) ≤
      (1000 / 749 : Rat) ^ (n - 1) * ((vector.normSq : Int) : Rat) := by
  have bound := Hex.lllNative_short_vector basis delta (by norm_num [delta]) (by norm_num [delta])
    positive independent member nonzero
  norm_num [delta] at bound
  exact bound

end HermiteSVP.Lll.Core
