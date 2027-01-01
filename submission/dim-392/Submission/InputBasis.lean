import Challenge
import Submission.InitialBounds

namespace HermiteSVP.LLLInputBasis

open Matrix
open LLLBounds LLLGeometry LLLInitialBounds

/-- Challenge columns become the row basis expected by the exact LLL core. -/
def fromBasis {n : Nat} (basis : Basis n) : Hex.Matrix Int n n :=
  HexMatrixTheory.matrixEquiv.symm basis.transpose

theorem matrix_fromBasis {n : Nat} (basis : Basis n) :
    HexMatrixTheory.matrixEquiv (fromBasis basis) = basis.transpose :=
  Equiv.apply_symm_apply _ _

theorem entry_fromBasis {n : Nat} (basis : Basis n) (i j : Fin n) :
    ((fromBasis basis).row i)[j] = basis j i := by
  rw [Hex.Matrix.getElem_row, ← HexMatrixTheory.matrixEquiv_apply, matrix_fromBasis]
  rfl

private theorem gram_matrix {n m : Nat} (b : Hex.Matrix Int n m) :
    HexMatrixTheory.matrixEquiv (Hex.Matrix.gramMatrix b) =
      HexMatrixTheory.matrixEquiv b * (HexMatrixTheory.matrixEquiv b).transpose := by
  ext i j
  rw [HexMatrixTheory.matrixEquiv_apply, Hex.Matrix.getElem_gramMatrix,
    Matrix.mul_apply, HexMatrixTheory.dotProduct_eq]
  unfold dotProduct
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.transpose_apply]
  grind

/-- The full native Gram determinant is the square of the integer determinant. -/
theorem gramDet_square {n : Nat} (b : Hex.Matrix Int n n) :
    (Hex.GramSchmidt.Int.gramDet b n le_rfl : Int) =
      (HexMatrixTheory.matrixEquiv b).det ^ 2 := by
  have full : HexMatrixTheory.matrixEquiv
      (Hex.GramSchmidt.leadingGramMatrixInt b n le_rfl) =
      HexMatrixTheory.matrixEquiv b * (HexMatrixTheory.matrixEquiv b).transpose := by
    rw [Hex.GramSchmidt.leadingGramMatrixInt_eq_principalSubmatrix_gram,
      HexMatrixTheory.matrixEquiv_principalSubmatrix, gram_matrix]
    rfl
  unfold Hex.GramSchmidt.Int.gramDet
  rw [HexMatrixTheory.bareiss_eq_mathlib_det, full, Matrix.det_mul, Matrix.det_transpose,
    Int.toNat_of_nonneg (mul_self_nonneg _)]
  ring

theorem fromBasis_gramDet {n : Nat} (basis : Basis n) :
    (Hex.GramSchmidt.Int.gramDet (fromBasis basis) n le_rfl : Int) = basis.det ^ 2 := by
  rw [gramDet_square, matrix_fromBasis, Matrix.det_transpose]

/-- Native row-lattice membership gives the required column-lattice coefficients. -/
theorem memLattice_to_input {n : Nat} (basis : Basis n) (v : _root_.Vector Int n)
    (member : Hex.Matrix.memLattice (fromBasis basis) v) :
    InLattice basis (fun i => v[i]) := by
  rcases member with ⟨coefficients, combination⟩
  refine ⟨fun i => coefficients[i], fun i => ?_⟩
  have entry := congrArg (fun w : _root_.Vector Int n => w[i]) combination
  change (coefficients * fromBasis basis)[i] = v[i] at entry
  rw [Hex.Matrix.getElem_vecMul, HexMatrixTheory.dotProduct_eq] at entry
  change (∑ j : Fin n, ((fromBasis basis).col i)[j] * coefficients[j]) = v[i] at entry
  change v[i] = ∑ j : Fin n, basis i j * coefficients[j]
  calc
    _ = ∑ j : Fin n, ((fromBasis basis).col i)[j] * coefficients[j] := entry.symm
    _ = _ := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Hex.Matrix.getElem_col, ← HexMatrixTheory.matrixEquiv_apply, matrix_fromBasis]
      rfl

/-- Nonsingular square integer matrices have positive leading Gram determinants. -/
theorem independent_of_det {n : Nat} (b : Hex.Matrix Int n n)
    (nonzero : (HexMatrixTheory.matrixEquiv b).det ≠ 0) : b.independent := by
  apply Hex.GramSchmidt.Int.independent_of_det_positive b
  intro k hk _
  have determinant := HexMatrixTheory.det_eq (Hex.Matrix.principalSubmatrix (Hex.Matrix.gramMatrix b) k hk)
  refine lt_of_lt_of_eq ?_ determinant.symm
  apply (Int.cast_pos (R := Real)).mp
  change 0 < (Int.castRingHom Real) (HexMatrixTheory.matrixEquiv
    (Hex.Matrix.principalSubmatrix (Hex.Matrix.gramMatrix b) k hk)).det
  rw [(Int.castRingHom Real).map_det, HexMatrixTheory.matrixEquiv_principalSubmatrix,
    gram_matrix]
  let realRows : Matrix (Fin n) (Fin n) Real :=
    (HexMatrixTheory.matrixEquiv b).map (Int.castRingHom Real)
  have realNonzero : realRows.det ≠ 0 := by
    dsimp only [realRows]
    change ((Int.castRingHom Real).mapMatrix (HexMatrixTheory.matrixEquiv b)).det ≠ 0
    rw [← (Int.castRingHom Real).map_det]
    change ((HexMatrixTheory.matrixEquiv b).det : Real) ≠ 0
    exact_mod_cast nonzero
  have gramPositive : (realRows * realRows.transpose).PosDef := by
    have semidefinite := Matrix.posSemidef_self_mul_conjTranspose realRows
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at semidefinite
    apply semidefinite.posDef_iff_det_ne_zero.mpr
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero realNonzero realNonzero
  have prefixPositive := gramPositive.submatrix (Fin.castLE_injective hk)
  have matrixCast :
      (HexMatrixTheory.matrixEquiv b * (HexMatrixTheory.matrixEquiv b).transpose).map
        (Int.castRingHom Real) = realRows * realRows.transpose := by
    rw [Matrix.map_mul]
    rfl
  have prefixCast := congrArg (fun X : Matrix (Fin n) (Fin n) Real =>
    X.submatrix (Fin.castLE hk) (Fin.castLE hk)) matrixCast
  change 0 < (((HexMatrixTheory.matrixEquiv b * (HexMatrixTheory.matrixEquiv b).transpose).map
    (Int.castRingHom Real)).submatrix (Fin.castLE hk) (Fin.castLE hk)).det
  rw [prefixCast]
  exact prefixPositive.det_pos

theorem fromBasis_independent {n : Nat} (basis : Basis n) (nonzero : basis.det ≠ 0) :
    (fromBasis basis).independent := by
  apply independent_of_det
  rw [matrix_fromBasis, Matrix.det_transpose]
  exact nonzero

theorem fromBasis_entries {p n : Nat} (positive : 0 < p) (precision : p ≤ 4)
    (basis : Basis n) (input : RiscvDimensionInput p basis) : EntryBound (fromBasis basis) := by
  have bits : riscvDimensionEntryBits p = 17 := by interval_cases p <;> rfl
  intro i j
  rw [entry_fromBasis]
  have bound := input.2 j i
  rw [bits] at bound
  exact bound

/-- The entire input contract supplies the native positive Gram-growth invariant. -/
theorem eligible_initial_growth {p n : Nat} (positive : 0 < p) (dimension : n ≤ p)
    (precision : p ≤ 4) (basis : Basis n) (input : RiscvDimensionInput p basis) :
    GramGrowth n (initialDAt (fromBasis basis)) :=
  initial_growth (fromBasis basis) (by omega) (fromBasis_entries positive precision basis input)
    (fromBasis_independent basis input.1)

theorem eligible_initial_rows {p n : Nat} (positive : 0 < p) (dimension : n ≤ p)
    (precision : p ≤ 4) (basis : Basis n) (input : RiscvDimensionInput p basis) (i : Fin n) :
    rowNorm (fromBasis basis) i ≤ A :=
  initial_rows (fromBasis basis) (by omega) (fromBasis_entries positive precision basis input) i

end HermiteSVP.LLLInputBasis
