import RiscvCandidate.LLLInputBounds
import RiscvCandidate.LLLLoopBound

/-!
The bounded exact-integer algorithm implemented by the candidate image.
For every permitted input, 16,808 iterations give the same answer as complete
LLL reduction. Its first row is a valid answer and fits in the output words.

These theorems concern the integer algorithm. The concrete instruction stream
still needs a refinement proof before it is a RISC-V certificate.
-/

namespace HermiteSVP.RiscvCandidate

open Hex.Internal

def baselineIterations : Nat := 16808

def boundedBasis {n : Nat} (basis : Basis n) (hn : 0 < n) : Hex.Matrix Int n n :=
  lllLoop (LLLState.ofBasis (hexBasis basis)) 1 (77 / 96)
    (by norm_num) (by norm_num) (by decide) hn baselineIterations

def boundedVector {n : Nat} (basis : Basis n) (hn : 0 < n) : Vector n :=
  fromHexVector ((boundedBasis basis hn).row ⟨0, hn⟩)

theorem boundedBasis_eq_lllBasis {n : Nat} (basis : Basis n)
    (input : RiscvInput basis) :
    boundedBasis basis input.1 = lllBasis basis input.1 := by
  exact nativeLoop_16808_eq_aux (LLLState.ofBasis (hexBasis basis)) input.1
    input.2.1 (HexLLLTheory.LLLState.ofBasis_valid _)
    (hexBasis_independent basis input.2.2.1)
    (hexBasis_initial_potential_bound input.2.1 basis input.2.2.2)

theorem boundedVector_eq_lllVector {n : Nat} (basis : Basis n)
    (input : RiscvInput basis) :
    boundedVector basis input.1 = lllVector basis input.1 := by
  unfold boundedVector lllVector
  rw [boundedBasis_eq_lllBasis basis input]

theorem boundedVector_shortVector {n : Nat} (basis : Basis n)
    (input : RiscvInput basis) : ShortVector basis (boundedVector basis input.1) := by
  rw [boundedVector_eq_lllVector basis input]
  exact lllVector_shortVector basis input.1 input.2.1 input.2.2.1

theorem boundedVector_coordinate_bound {n : Nat} (basis : Basis n)
    (input : RiscvInput basis) (i : Fin n) :
    |boundedVector basis input.1 i| ≤ 2 ^ 24 :=
  finite_output_bound input.1 input.2.1 basis input.2.2.2
    (boundedVector basis input.1) (boundedVector_shortVector basis input).2.2 i

/-- The ambient coordinates have an exact signed 64-bit representation. -/
theorem boundedVector_signed_word {n : Nat} (basis : Basis n)
    (input : RiscvInput basis) (i : Fin n) :
    (BitVec.ofInt 64 (boundedVector basis input.1 i)).toInt =
      boundedVector basis input.1 i := by
  have bound := boundedVector_coordinate_bound basis input i
  have lower := (abs_le.mp bound).1
  have upper := (abs_le.mp bound).2
  apply BitVec.toInt_ofInt_eq_self
  all_goals norm_num at * <;> omega

end HermiteSVP.RiscvCandidate
