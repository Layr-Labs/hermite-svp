import Challenge

namespace HermiteSVP.RiscvChallenge

/-- Explicit cofactor formulas computed by the RV64 implementation. -/
theorem det2 (b : Basis 2) : b.det =
    b 0 0 * b 1 1 - b 0 1 * b 1 0 := by
  exact Matrix.det_fin_two b

theorem det3 (b : Basis 3) : b.det =
    b 0 0 * (b 1 1 * b 2 2 - b 1 2 * b 2 1) -
    b 0 1 * (b 1 0 * b 2 2 - b 1 2 * b 2 0) +
    b 0 2 * (b 1 0 * b 2 1 - b 1 1 * b 2 0) := by
  rw [Matrix.det_fin_three]
  ring

theorem det4 (b : Basis 4) : b.det =
    b 0 0 * (b 1 1 * (b 2 2 * b 3 3 - b 2 3 * b 3 2) - b 1 2 * (b 2 1 * b 3 3 - b 2 3 * b 3 1) + b 1 3 * (b 2 1 * b 3 2 - b 2 2 * b 3 1)) -
    b 0 1 * (b 1 0 * (b 2 2 * b 3 3 - b 2 3 * b 3 2) - b 1 2 * (b 2 0 * b 3 3 - b 2 3 * b 3 0) + b 1 3 * (b 2 0 * b 3 2 - b 2 2 * b 3 0)) +
    b 0 2 * (b 1 0 * (b 2 1 * b 3 3 - b 2 3 * b 3 1) - b 1 1 * (b 2 0 * b 3 3 - b 2 3 * b 3 0) + b 1 3 * (b 2 0 * b 3 1 - b 2 1 * b 3 0)) -
    b 0 3 * (b 1 0 * (b 2 1 * b 3 2 - b 2 2 * b 3 1) - b 1 1 * (b 2 0 * b 3 2 - b 2 2 * b 3 0) + b 1 2 * (b 2 0 * b 3 1 - b 2 1 * b 3 0)) := by
  have exp4 (A : Basis 4) := Matrix.det_succ_row_zero A
  simp only [exp4, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove]
  norm_num [Fin.castSucc, Fin.succ]
  ring

theorem det5 (b : Basis 5) : b.det =
    ((b 0 0 * b 1 1 - b 0 1 * b 1 0)) * (b 2 2 * (b 3 3 * b 4 4 - b 3 4 * b 4 3) - b 2 3 * (b 3 2 * b 4 4 - b 3 4 * b 4 2) + b 2 4 * (b 3 2 * b 4 3 - b 3 3 * b 4 2))
    - ((b 0 0 * b 1 2 - b 0 2 * b 1 0)) * (b 2 1 * (b 3 3 * b 4 4 - b 3 4 * b 4 3) - b 2 3 * (b 3 1 * b 4 4 - b 3 4 * b 4 1) + b 2 4 * (b 3 1 * b 4 3 - b 3 3 * b 4 1))
    + ((b 0 0 * b 1 3 - b 0 3 * b 1 0)) * (b 2 1 * (b 3 2 * b 4 4 - b 3 4 * b 4 2) - b 2 2 * (b 3 1 * b 4 4 - b 3 4 * b 4 1) + b 2 4 * (b 3 1 * b 4 2 - b 3 2 * b 4 1))
    - ((b 0 0 * b 1 4 - b 0 4 * b 1 0)) * (b 2 1 * (b 3 2 * b 4 3 - b 3 3 * b 4 2) - b 2 2 * (b 3 1 * b 4 3 - b 3 3 * b 4 1) + b 2 3 * (b 3 1 * b 4 2 - b 3 2 * b 4 1))
    + ((b 0 1 * b 1 2 - b 0 2 * b 1 1)) * (b 2 0 * (b 3 3 * b 4 4 - b 3 4 * b 4 3) - b 2 3 * (b 3 0 * b 4 4 - b 3 4 * b 4 0) + b 2 4 * (b 3 0 * b 4 3 - b 3 3 * b 4 0))
    - ((b 0 1 * b 1 3 - b 0 3 * b 1 1)) * (b 2 0 * (b 3 2 * b 4 4 - b 3 4 * b 4 2) - b 2 2 * (b 3 0 * b 4 4 - b 3 4 * b 4 0) + b 2 4 * (b 3 0 * b 4 2 - b 3 2 * b 4 0))
    + ((b 0 1 * b 1 4 - b 0 4 * b 1 1)) * (b 2 0 * (b 3 2 * b 4 3 - b 3 3 * b 4 2) - b 2 2 * (b 3 0 * b 4 3 - b 3 3 * b 4 0) + b 2 3 * (b 3 0 * b 4 2 - b 3 2 * b 4 0))
    + ((b 0 2 * b 1 3 - b 0 3 * b 1 2)) * (b 2 0 * (b 3 1 * b 4 4 - b 3 4 * b 4 1) - b 2 1 * (b 3 0 * b 4 4 - b 3 4 * b 4 0) + b 2 4 * (b 3 0 * b 4 1 - b 3 1 * b 4 0))
    - ((b 0 2 * b 1 4 - b 0 4 * b 1 2)) * (b 2 0 * (b 3 1 * b 4 3 - b 3 3 * b 4 1) - b 2 1 * (b 3 0 * b 4 3 - b 3 3 * b 4 0) + b 2 3 * (b 3 0 * b 4 1 - b 3 1 * b 4 0))
    + ((b 0 3 * b 1 4 - b 0 4 * b 1 3)) * (b 2 0 * (b 3 1 * b 4 2 - b 3 2 * b 4 1) - b 2 1 * (b 3 0 * b 4 2 - b 3 2 * b 4 0) + b 2 2 * (b 3 0 * b 4 1 - b 3 1 * b 4 0)) := by
  have exp5 (A : Basis 5) := Matrix.det_succ_row_zero A
  have exp4 (A : Basis 4) := Matrix.det_succ_row_zero A
  simp only [exp5, exp4, Fin.sum_univ_five, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
  norm_num [Fin.castSucc, Fin.succ]
  ring

/-- Generalized Laplace expansion between rows 0,1,2 and rows 3,4,5. -/
theorem det6 (b : Basis 6) : b.det =
    (b 0 0 * (b 1 1 * b 2 2 - b 1 2 * b 2 1) - b 0 1 * (b 1 0 * b 2 2 - b 1 2 * b 2 0) + b 0 2 * (b 1 0 * b 2 1 - b 1 1 * b 2 0)) * (b 3 3 * (b 4 4 * b 5 5 - b 4 5 * b 5 4) - b 3 4 * (b 4 3 * b 5 5 - b 4 5 * b 5 3) + b 3 5 * (b 4 3 * b 5 4 - b 4 4 * b 5 3)) - (b 0 0 * (b 1 1 * b 2 3 - b 1 3 * b 2 1) - b 0 1 * (b 1 0 * b 2 3 - b 1 3 * b 2 0) + b 0 3 * (b 1 0 * b 2 1 - b 1 1 * b 2 0)) * (b 3 2 * (b 4 4 * b 5 5 - b 4 5 * b 5 4) - b 3 4 * (b 4 2 * b 5 5 - b 4 5 * b 5 2) + b 3 5 * (b 4 2 * b 5 4 - b 4 4 * b 5 2)) + (b 0 0 * (b 1 1 * b 2 4 - b 1 4 * b 2 1) - b 0 1 * (b 1 0 * b 2 4 - b 1 4 * b 2 0) + b 0 4 * (b 1 0 * b 2 1 - b 1 1 * b 2 0)) * (b 3 2 * (b 4 3 * b 5 5 - b 4 5 * b 5 3) - b 3 3 * (b 4 2 * b 5 5 - b 4 5 * b 5 2) + b 3 5 * (b 4 2 * b 5 3 - b 4 3 * b 5 2)) - (b 0 0 * (b 1 1 * b 2 5 - b 1 5 * b 2 1) - b 0 1 * (b 1 0 * b 2 5 - b 1 5 * b 2 0) + b 0 5 * (b 1 0 * b 2 1 - b 1 1 * b 2 0)) * (b 3 2 * (b 4 3 * b 5 4 - b 4 4 * b 5 3) - b 3 3 * (b 4 2 * b 5 4 - b 4 4 * b 5 2) + b 3 4 * (b 4 2 * b 5 3 - b 4 3 * b 5 2)) + (b 0 0 * (b 1 2 * b 2 3 - b 1 3 * b 2 2) - b 0 2 * (b 1 0 * b 2 3 - b 1 3 * b 2 0) + b 0 3 * (b 1 0 * b 2 2 - b 1 2 * b 2 0)) * (b 3 1 * (b 4 4 * b 5 5 - b 4 5 * b 5 4) - b 3 4 * (b 4 1 * b 5 5 - b 4 5 * b 5 1) + b 3 5 * (b 4 1 * b 5 4 - b 4 4 * b 5 1)) - (b 0 0 * (b 1 2 * b 2 4 - b 1 4 * b 2 2) - b 0 2 * (b 1 0 * b 2 4 - b 1 4 * b 2 0) + b 0 4 * (b 1 0 * b 2 2 - b 1 2 * b 2 0)) * (b 3 1 * (b 4 3 * b 5 5 - b 4 5 * b 5 3) - b 3 3 * (b 4 1 * b 5 5 - b 4 5 * b 5 1) + b 3 5 * (b 4 1 * b 5 3 - b 4 3 * b 5 1)) + (b 0 0 * (b 1 2 * b 2 5 - b 1 5 * b 2 2) - b 0 2 * (b 1 0 * b 2 5 - b 1 5 * b 2 0) + b 0 5 * (b 1 0 * b 2 2 - b 1 2 * b 2 0)) * (b 3 1 * (b 4 3 * b 5 4 - b 4 4 * b 5 3) - b 3 3 * (b 4 1 * b 5 4 - b 4 4 * b 5 1) + b 3 4 * (b 4 1 * b 5 3 - b 4 3 * b 5 1)) + (b 0 0 * (b 1 3 * b 2 4 - b 1 4 * b 2 3) - b 0 3 * (b 1 0 * b 2 4 - b 1 4 * b 2 0) + b 0 4 * (b 1 0 * b 2 3 - b 1 3 * b 2 0)) * (b 3 1 * (b 4 2 * b 5 5 - b 4 5 * b 5 2) - b 3 2 * (b 4 1 * b 5 5 - b 4 5 * b 5 1) + b 3 5 * (b 4 1 * b 5 2 - b 4 2 * b 5 1)) - (b 0 0 * (b 1 3 * b 2 5 - b 1 5 * b 2 3) - b 0 3 * (b 1 0 * b 2 5 - b 1 5 * b 2 0) + b 0 5 * (b 1 0 * b 2 3 - b 1 3 * b 2 0)) * (b 3 1 * (b 4 2 * b 5 4 - b 4 4 * b 5 2) - b 3 2 * (b 4 1 * b 5 4 - b 4 4 * b 5 1) + b 3 4 * (b 4 1 * b 5 2 - b 4 2 * b 5 1)) + (b 0 0 * (b 1 4 * b 2 5 - b 1 5 * b 2 4) - b 0 4 * (b 1 0 * b 2 5 - b 1 5 * b 2 0) + b 0 5 * (b 1 0 * b 2 4 - b 1 4 * b 2 0)) * (b 3 1 * (b 4 2 * b 5 3 - b 4 3 * b 5 2) - b 3 2 * (b 4 1 * b 5 3 - b 4 3 * b 5 1) + b 3 3 * (b 4 1 * b 5 2 - b 4 2 * b 5 1)) - (b 0 1 * (b 1 2 * b 2 3 - b 1 3 * b 2 2) - b 0 2 * (b 1 1 * b 2 3 - b 1 3 * b 2 1) + b 0 3 * (b 1 1 * b 2 2 - b 1 2 * b 2 1)) * (b 3 0 * (b 4 4 * b 5 5 - b 4 5 * b 5 4) - b 3 4 * (b 4 0 * b 5 5 - b 4 5 * b 5 0) + b 3 5 * (b 4 0 * b 5 4 - b 4 4 * b 5 0)) + (b 0 1 * (b 1 2 * b 2 4 - b 1 4 * b 2 2) - b 0 2 * (b 1 1 * b 2 4 - b 1 4 * b 2 1) + b 0 4 * (b 1 1 * b 2 2 - b 1 2 * b 2 1)) * (b 3 0 * (b 4 3 * b 5 5 - b 4 5 * b 5 3) - b 3 3 * (b 4 0 * b 5 5 - b 4 5 * b 5 0) + b 3 5 * (b 4 0 * b 5 3 - b 4 3 * b 5 0)) - (b 0 1 * (b 1 2 * b 2 5 - b 1 5 * b 2 2) - b 0 2 * (b 1 1 * b 2 5 - b 1 5 * b 2 1) + b 0 5 * (b 1 1 * b 2 2 - b 1 2 * b 2 1)) * (b 3 0 * (b 4 3 * b 5 4 - b 4 4 * b 5 3) - b 3 3 * (b 4 0 * b 5 4 - b 4 4 * b 5 0) + b 3 4 * (b 4 0 * b 5 3 - b 4 3 * b 5 0)) - (b 0 1 * (b 1 3 * b 2 4 - b 1 4 * b 2 3) - b 0 3 * (b 1 1 * b 2 4 - b 1 4 * b 2 1) + b 0 4 * (b 1 1 * b 2 3 - b 1 3 * b 2 1)) * (b 3 0 * (b 4 2 * b 5 5 - b 4 5 * b 5 2) - b 3 2 * (b 4 0 * b 5 5 - b 4 5 * b 5 0) + b 3 5 * (b 4 0 * b 5 2 - b 4 2 * b 5 0)) + (b 0 1 * (b 1 3 * b 2 5 - b 1 5 * b 2 3) - b 0 3 * (b 1 1 * b 2 5 - b 1 5 * b 2 1) + b 0 5 * (b 1 1 * b 2 3 - b 1 3 * b 2 1)) * (b 3 0 * (b 4 2 * b 5 4 - b 4 4 * b 5 2) - b 3 2 * (b 4 0 * b 5 4 - b 4 4 * b 5 0) + b 3 4 * (b 4 0 * b 5 2 - b 4 2 * b 5 0)) - (b 0 1 * (b 1 4 * b 2 5 - b 1 5 * b 2 4) - b 0 4 * (b 1 1 * b 2 5 - b 1 5 * b 2 1) + b 0 5 * (b 1 1 * b 2 4 - b 1 4 * b 2 1)) * (b 3 0 * (b 4 2 * b 5 3 - b 4 3 * b 5 2) - b 3 2 * (b 4 0 * b 5 3 - b 4 3 * b 5 0) + b 3 3 * (b 4 0 * b 5 2 - b 4 2 * b 5 0)) + (b 0 2 * (b 1 3 * b 2 4 - b 1 4 * b 2 3) - b 0 3 * (b 1 2 * b 2 4 - b 1 4 * b 2 2) + b 0 4 * (b 1 2 * b 2 3 - b 1 3 * b 2 2)) * (b 3 0 * (b 4 1 * b 5 5 - b 4 5 * b 5 1) - b 3 1 * (b 4 0 * b 5 5 - b 4 5 * b 5 0) + b 3 5 * (b 4 0 * b 5 1 - b 4 1 * b 5 0)) - (b 0 2 * (b 1 3 * b 2 5 - b 1 5 * b 2 3) - b 0 3 * (b 1 2 * b 2 5 - b 1 5 * b 2 2) + b 0 5 * (b 1 2 * b 2 3 - b 1 3 * b 2 2)) * (b 3 0 * (b 4 1 * b 5 4 - b 4 4 * b 5 1) - b 3 1 * (b 4 0 * b 5 4 - b 4 4 * b 5 0) + b 3 4 * (b 4 0 * b 5 1 - b 4 1 * b 5 0)) + (b 0 2 * (b 1 4 * b 2 5 - b 1 5 * b 2 4) - b 0 4 * (b 1 2 * b 2 5 - b 1 5 * b 2 2) + b 0 5 * (b 1 2 * b 2 4 - b 1 4 * b 2 2)) * (b 3 0 * (b 4 1 * b 5 3 - b 4 3 * b 5 1) - b 3 1 * (b 4 0 * b 5 3 - b 4 3 * b 5 0) + b 3 3 * (b 4 0 * b 5 1 - b 4 1 * b 5 0)) - (b 0 3 * (b 1 4 * b 2 5 - b 1 5 * b 2 4) - b 0 4 * (b 1 3 * b 2 5 - b 1 5 * b 2 3) + b 0 5 * (b 1 3 * b 2 4 - b 1 4 * b 2 3)) * (b 3 0 * (b 4 1 * b 5 2 - b 4 2 * b 5 1) - b 3 1 * (b 4 0 * b 5 2 - b 4 2 * b 5 0) + b 3 2 * (b 4 0 * b 5 1 - b 4 1 * b 5 0)) := by
  have exp6 (A : Basis 6) := Matrix.det_succ_row_zero A
  have exp5 (A : Basis 5) := Matrix.det_succ_row_zero A
  have exp4 (A : Basis 4) := Matrix.det_succ_row_zero A
  simp only [exp6, exp5, exp4, Fin.sum_univ_six, Fin.sum_univ_five,
    Fin.sum_univ_four, Fin.sum_univ_three, Matrix.det_fin_three,
    Matrix.submatrix_apply, Fin.succAbove]
  norm_num [Fin.castSucc, Fin.succ]
  ring

end HermiteSVP.RiscvChallenge
