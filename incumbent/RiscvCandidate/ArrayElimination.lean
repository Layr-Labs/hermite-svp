module

public import RiscvCandidate.HexGramSchmidt.Int.Combination
import all RiscvCandidate.HexGramSchmidt.Int.Core
import all RiscvCandidate.HexGramSchmidt.Int.Invariant

public section

namespace HermiteSVP.RiscvCandidate

open Hex Hex.GramSchmidt.Int

/-- Matrix/array correspondence during the fraction-free initialization.
The result applies before the final column is copied, so both implementations
have exactly the same step counter. -/
theorem elimination_arrays_match {n : Nat}
    (array : ScaledCoeffArrayState) (matrix : Hex.Matrix.BareissState Int n)
    (step : array.step = matrix.step)
    (entries : rowsToMatrix array.matrix n = matrix.matrix)
    (previous : array.prevPivot = matrix.prevPivot)
    (size : array.matrix.size = n)
    (rowSize : ∀ r, r < n → array.matrix[r]!.size = n)
    (fuel : Nat) (room : matrix.step + fuel < n)
    (regular : (Hex.Matrix.noPivotLoop fuel matrix).singularStep = none) :
    let a := scaledCoeffArrayLoop n fuel array
    let m := Hex.Matrix.noPivotLoop fuel matrix
    a.step = m.step ∧ rowsToMatrix a.matrix n = m.matrix ∧
      a.prevPivot = m.prevPivot ∧ a.matrix.size = n ∧
      (∀ r, r < n → a.matrix[r]!.size = n) := by
  induction fuel generalizing array matrix with
  | zero => exact ⟨step, entries, previous, size, rowSize⟩
  | succ fuel ih =>
    have nextRoom : matrix.step + 1 < n := by omega
    have current : matrix.step < n := by omega
    let k : Fin n := ⟨matrix.step, current⟩
    have pivot : getArrayEntry array.matrix array.step array.step = matrix.matrix[k][k] := by
      rw [step, getArrayEntry_eq_rowsToMatrix array.matrix k k, entries]
    by_cases zero : matrix.matrix[k][k] = 0
    · rw [Hex.Matrix.noPivotLoop_of_singular fuel matrix nextRoom zero] at regular
      simp at regular
    · have nonzero : getArrayEntry array.matrix array.step array.step ≠ 0 := by
        rw [pivot]; exact zero
      rw [scaledCoeffArrayLoop_of_regular fuel array (by omega) (by omega) nonzero,
        Hex.Matrix.noPivotLoop_of_regular fuel matrix nextRoom zero]
      apply ih
      · simpa only using congrArg (· + 1) step
      · rw [rowsToMatrix_stepScaledRows_eq _ _ _ _ size rowSize, entries, pivot, step, previous]
        rfl
      · exact pivot
      · rw [stepScaledRows_size]; exact size
      · intro r hr
        exact stepScaledRows_rows_size array.matrix n array.step _ _ size rowSize r hr
      · dsimp only
        omega
      · simpa only [Hex.Matrix.noPivotLoop_of_regular fuel matrix nextRoom zero] using regular

/-- The program's fraction-free array prefix, prior to copying column `k`. -/
def eliminationArrayPrefix {n m : Nat} (basis : Hex.Matrix Int n m) (k : Nat) :
    ScaledCoeffArrayState :=
  scaledCoeffArrayLoop n k
    { step := 0, matrix := gramRows basis, coeffs := zeroRows n, prevPivot := 1 }

/-- The exact initial array computation and ordinary no-pivot matrix
recurrence expose the same matrix and previous divisor at every live column. -/
theorem elimination_prefix_matches {n m : Nat} (basis : Hex.Matrix Int n m)
    (k : Nat) (hk : k < n)
    (regular : (Hex.Matrix.noPivotLoop k
      (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis))).singularStep = none) :
    let a := eliminationArrayPrefix basis k
    let m := Hex.Matrix.noPivotLoop k (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis))
    a.step = m.step ∧ rowsToMatrix a.matrix n = m.matrix ∧
      a.prevPivot = m.prevPivot ∧ a.matrix.size = n ∧
      (∀ r, r < n → a.matrix[r]!.size = n) := by
  apply elimination_arrays_match _ _ rfl
  · exact rowsToMatrix_gramRows basis
  · rfl
  · exact gramRows_size basis
  · exact gramRows_row_size basis
  · change 0 + k < n
    omega
  · exact regular


/-- One completed row-major elimination sweep has the ordinary matrix
update semantics used by the bordered-minor invariant. -/
theorem elimination_step_matrix_eq {n : Nat} (rows : Array (Array Int))
    (k : Nat) (pivot previous : Int) (size : rows.size = n)
    (rowSize : ∀ r, r < n → rows[r]!.size = n) :
    rowsToMatrix (stepScaledRows rows n k pivot previous) n =
      Hex.Matrix.stepMatrix (rowsToMatrix rows n) k pivot previous :=
  rowsToMatrix_stepScaledRows_eq rows k pivot previous size rowSize

end HermiteSVP.RiscvCandidate
