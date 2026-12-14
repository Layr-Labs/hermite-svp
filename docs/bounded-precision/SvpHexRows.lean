import SvpQR
import HexMatrix.Lattice
import HexGramSchmidtTheory.Basic
import HexRowReduceTheory.RankSpanNullspace

/-! Transport Hex's integer row lattices to real column lattices and transport Gram-Schmidt coefficients. -/

open Matrix InnerProductSpace
open scoped Matrix RealInnerProductSpace

namespace HermiteSVP.Precision

/-- Read a Hex row basis as the challenge's integer column basis. -/
def hexColumns {t : ℕ} (b : Hex.Matrix ℤ t t) : Basis t :=
  (HexMatrixTheory.matrixEquiv b)ᵀ

theorem hex_memLattice_iff {t : ℕ} (b : Hex.Matrix ℤ t t) (w : Vector t) :
    Hex.Matrix.memLattice b (HexMatrixTheory.vectorEquiv.symm w) ↔ InLattice (hexColumns b) w := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨HexMatrixTheory.vectorEquiv z, fun i => ?_⟩
    have h := congrArg (fun a => HexMatrixTheory.vectorEquiv a i) hz
    rw [show HexMatrixTheory.vectorEquiv (Hex.Matrix.vecMul z b) i =
      (Fintype.linearCombination ℤ (Matrix.row (HexMatrixTheory.matrixEquiv b))
        (HexMatrixTheory.vectorEquiv z)) i from
        congrFun (HexMatrixTheory.vectorEquiv_vecMul b z) i] at h
    simpa [Fintype.linearCombination_apply, Finset.sum_apply, hexColumns, Hex.Matrix.row, mul_comm] using h.symm
  · rintro ⟨z, hz⟩
    refine ⟨HexMatrixTheory.vectorEquiv.symm z, HexMatrixTheory.vectorEquiv.injective ?_⟩
    rw [HexMatrixTheory.vectorEquiv_vecMul, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Fintype.linearCombination_apply]
    funext i
    simpa [hexColumns, Hex.Matrix.row, Finset.sum_apply, mul_comm] using (hz i).symm

theorem hex_row_eq_column {t : ℕ} (b : Hex.Matrix ℤ t t) :
    Hex.GramSchmidtTheory.intRowFamily b = column (castBasis (hexColumns b)) := by
  funext i
  ext j
  simp [Hex.GramSchmidtTheory.intRowFamily, Hex.GramSchmidtTheory.ratRowFamily,
    Hex.GramSchmidtTheory.castIntMatrix, Hex.GramSchmidtTheory.rowToEuclidean,
    hexColumns, castBasis, column, HexMatrixTheory.matrixEquiv_apply, Hex.Matrix.row]

theorem hex_coeff_eq {t : ℕ} (b : Hex.Matrix ℤ t t) {i j : Fin t} (h : i < j) :
    ((Hex.GramSchmidt.Int.coeffs b)[j][i] : ℝ) =
      ⟪gramSchmidt ℝ (column (castBasis (hexColumns b))) i,
        column (castBasis (hexColumns b)) j⟫ /
      ‖gramSchmidt ℝ (column (castBasis (hexColumns b))) i‖ ^ 2 := by
  rw [← hex_row_eq_column, ← Hex.GramSchmidtTheory.int_basis_row_eq_gramSchmidt]
  exact Hex.GramSchmidtTheory.rat_coeffs_lower_projection_real
    (Hex.GramSchmidtTheory.castIntMatrix b) h

end HermiteSVP.Precision
