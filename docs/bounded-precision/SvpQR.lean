import SvpRationalBasis
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! Orthonormal coordinates for a real column basis, with entry formulas
in the normalization used by classical LLL. -/

open Matrix InnerProductSpace
open scoped Matrix RealInnerProductSpace

namespace HermiteSVP.Precision

theorem column_linearIndependent {t : ℕ} (C : Square t) (hC : C.det ≠ 0) :
    LinearIndependent ℝ (column C) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin t → ℝ)).symm
  exact (Matrix.linearIndependent_cols_of_det_ne_zero hC).map' e.toLinearMap e.ker

theorem gramSchmidt_qr {t : ℕ} (C : Square t) (hC : C.det ≠ 0) :
    ∃ Q R : Square t, star Q * Q = 1 ∧ Q * R = C ∧ R.IsUpperTriangular ∧
      (∀ i, R i i = ‖gramSchmidt ℝ (column C) i‖) ∧
      (∀ i j, R i j * R i i = ⟪gramSchmidt ℝ (column C) i, column C j⟫) := by
  let f := column C
  let gs := gramSchmidt ℝ f
  have hcard : Module.finrank ℝ (Space t) = Fintype.card (Fin t) := by simp
  have hgs : ∀ i, gs i ≠ 0 := fun i => gramSchmidt_ne_zero i (column_linearIndependent C hC)
  let e := gramSchmidtOrthonormalBasis hcard f
  let std := EuclideanSpace.basisFun (Fin t) ℝ
  let Q := std.toBasis.toMatrix e
  let R := e.toBasis.toMatrix f
  have hQ : star Q * Q = 1 :=
    std.toMatrix_orthonormalBasis_conjTranspose_mul_self e
  have hfact : Q * R = C := by
    ext i j
    have h := congrArg (fun z : Space t => z i) (e.sum_repr (f j))
    change ∑ k, Q i k * R k j = C i j
    simpa [Q, R, std, Module.Basis.toMatrix_apply, f, column, mul_comm] using h
  have hval (i j : Fin t) : R i j = ‖gs i‖⁻¹ * ⟪gs i, f j⟫ := by
    change e.repr (f j) i = _
    rw [OrthonormalBasis.repr_apply_apply]
    have he : e i = ‖gs i‖⁻¹ • gs i := by
      apply gramSchmidtOrthonormalBasis_apply hcard
      simp [gramSchmidtNormed, gs, hgs i]
    rw [he, real_inner_smul_left]
  have hself (i : Fin t) : ⟪gs i, f i⟫ = ‖gs i‖ ^ 2 := by
    conv_lhs => rw [gramSchmidt_def'' ℝ f i]
    rw [inner_add_right, real_inner_self_eq_norm_sq, inner_sum]
    refine (congrArg (fun x : ℝ => ‖gs i‖ ^ 2 + x) ?_).trans (add_zero _)
    apply Finset.sum_eq_zero
    intro j hj
    rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ f
      (Finset.mem_Iio.mp hj).ne.symm, mul_zero]
  have hdiag (i : Fin t) : R i i = ‖gs i‖ := by
    rw [hval, hself]
    field_simp [norm_ne_zero_iff.mpr (hgs i)]
  refine ⟨Q, R, hQ, hfact, gramSchmidtOrthonormalBasis_inv_isUpperTriangular hcard f, hdiag, ?_⟩
  intro i j
  rw [hval, hdiag]
  field_simp [norm_ne_zero_iff.mpr (hgs i)]
  rfl

end HermiteSVP.Precision
