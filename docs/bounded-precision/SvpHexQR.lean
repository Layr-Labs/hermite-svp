import SvpHexRows
import HexLLL.Reduced
import HexDeterminantTheory.CoreTransport
import HexMatrixTheory.Gram
import HexMatrixTheory.Submatrix
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! Transport Hex's reduction inequalities to the triangular factor used by the bit-cap proof. -/

open Matrix InnerProductSpace
open scoped Matrix RealInnerProductSpace

namespace HermiteSVP.Precision

private theorem hex_norm_eq {t : ℕ} (b : Hex.Matrix ℤ t t) (i : Fin t) :
    (Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis b) i : ℝ) =
      ‖gramSchmidt ℝ (column (castBasis (hexColumns b))) i‖ ^ 2 := by
  rw [← hex_row_eq_column, ← Hex.GramSchmidtTheory.int_basis_row_eq_gramSchmidt,
    ← real_inner_self_eq_norm_sq, Hex.GramSchmidtTheory.rowToEuclidean_inner]
  rfl

/-- Convert the native LLL inequalities into exact inequalities on the
triangular factor consumed by the width proof. -/
theorem hex_triangular_of_reduced {t : ℕ} (b : Hex.Matrix ℤ t t)
    (hd : (castBasis (hexColumns b)).det ≠ 0)
    (hred : Hex.isLLLReduced b (99 / 100) (1 / 2)) :
    ∃ Q R : Square t, star Q * Q = 1 ∧ Q * R = castBasis (hexColumns b) ∧
      R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧
      (∀ i j, i < j → |R i j| ≤ R i i / 2) ∧
      ∀ (i : ℕ) (hi : i + 1 < t),
        (99 / 100) * (R ⟨i, by omega⟩ ⟨i, by omega⟩) ^ 2 ≤
          (R ⟨i + 1, hi⟩ ⟨i + 1, hi⟩) ^ 2 + (R ⟨i, by omega⟩ ⟨i + 1, hi⟩) ^ 2 := by
  let C := castBasis (hexColumns b)
  obtain ⟨Q, R, hQ, hQR, htri, hdiag, hdot⟩ := gramSchmidt_qr C hd
  have hpos (i : Fin t) : 0 < R i i := by
    rw [hdiag]
    exact norm_pos_iff.mpr (gramSchmidt_ne_zero i (column_linearIndependent C hd))
  have hnorm (i : Fin t) :
      (Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis b) i : ℝ) = (R i i) ^ 2 := by
    rw [hex_norm_eq, hdiag]
  have hmu {i j : Fin t} (h : i < j) :
      ((Hex.GramSchmidt.Int.coeffs b)[j][i] : ℝ) * R i i = R i j := by
    rw [hex_coeff_eq b h]
    change (⟪gramSchmidt ℝ (column C) i, column C j⟫ /
      ‖gramSchmidt ℝ (column C) i‖ ^ 2) * R i i = _
    rw [← hdot, ← hdiag]
    field_simp [(hpos i).ne']
  obtain ⟨hsz, hlov⟩ := hred
  refine ⟨Q, R, hQ, hQR, htri, hpos, ?_, ?_⟩
  · intro i j hij
    let x : ℝ := ((Hex.GramSchmidt.Int.coeffs b)[j][i] : ℝ)
    have h : x * x ≤ (1 / 2 : ℝ) * (1 / 2) := by
      have hq : (Hex.GramSchmidt.Int.coeffs b)[j][i] *
          (Hex.GramSchmidt.Int.coeffs b)[j][i] ≤ (1 / 2 : ℚ) * (1 / 2) :=
        hsz j.val i.val j.isLt hij
      have hh := (Rat.cast_le (K := ℝ)).mpr hq
      push_cast at hh
      exact hh
    have hh : |x| ≤ 1 / 2 := by
      apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
      rw [sq_abs, pow_two, pow_two]
      exact h
    rw [← hmu hij, abs_mul, abs_of_pos (hpos i)]
    linarith [mul_le_mul_of_nonneg_right hh (hpos i).le]
  · intro i hi
    let I : Fin t := ⟨i, by omega⟩
    let J : Fin t := ⟨i + 1, hi⟩
    let x : ℝ := ((Hex.GramSchmidt.Int.coeffs b)[J][I] : ℝ)
    have h : (99 / 100 : ℝ) * (Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis b) I : ℝ) ≤
        (Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis b) J : ℝ) +
          x * x * (Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis b) I : ℝ) := by
      have hq : (99 / 100 : ℚ) * Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis b) I ≤
          Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis b) J +
            (Hex.GramSchmidt.Int.coeffs b)[J][I] * (Hex.GramSchmidt.Int.coeffs b)[J][I] *
              Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis b) I := hlov i hi
      have hh := (Rat.cast_le (K := ℝ)).mpr hq
      push_cast at hh
      exact hh
    rw [hnorm, hnorm] at h
    have hm : x * R I I = R I J := hmu (show I < J from Nat.lt_succ_self i)
    change (99 / 100) * (R I I) ^ 2 ≤ (R J J) ^ 2 + (R I J) ^ 2
    rw [← hm]
    convert h using 1
    ring


theorem hex_prefix_gram_det_pos {t : ℕ} (b : Hex.Matrix ℤ t t)
    (hd : (hexColumns b).det ≠ 0) (k : ℕ) (hk : k ≤ t) :
    0 < Hex.Matrix.det (Hex.Matrix.principalSubmatrix (Hex.Matrix.gramMatrix b) k hk) := by
  have hD := HexMatrixTheory.det_eq (Hex.Matrix.principalSubmatrix (Hex.Matrix.gramMatrix b) k hk)
  refine lt_of_lt_of_eq ?_ hD.symm
  apply (Int.cast_pos (R := ℝ)).mp
  change 0 < (Int.castRingHom ℝ) (HexMatrixTheory.matrixEquiv
    (Hex.Matrix.principalSubmatrix (Hex.Matrix.gramMatrix b) k hk)).det
  rw [(Int.castRingHom ℝ).map_det,
    HexMatrixTheory.matrixEquiv_principalSubmatrix, HexMatrixTheory.matrixEquiv_gramMatrix]
  let C := castBasis (hexColumns b)
  have hdC : C.det ≠ 0 := by
    change (castBasis (hexColumns b)).det ≠ 0
    rw [castBasis_det]
    exact_mod_cast hd
  have hG := Matrix.posDef_gram_of_linearIndependent (column_linearIndependent C hdC)
  let e := EuclideanSpace.basisFun (Fin t) ℝ
  have he : (Matrix.of fun i j => e.repr (column C j) i) = C := by ext i j; rfl
  rw [Matrix.gram_eq_conjTranspose_mul e, he, Matrix.conjTranspose_eq_transpose_of_trivial] at hG
  have hP := hG.submatrix (Fin.castLE_injective hk)
  have hm : (HexMatrixTheory.matrixEquiv b * (HexMatrixTheory.matrixEquiv b)ᵀ).map
      (Int.castRingHom ℝ) = Cᵀ * C := by
    rw [Matrix.map_mul]
    rfl
  have hm' := congrArg (fun X : Square t => X.submatrix (Fin.castLE hk) (Fin.castLE hk)) hm
  change 0 < (((HexMatrixTheory.matrixEquiv b * (HexMatrixTheory.matrixEquiv b)ᵀ).map
    (Int.castRingHom ℝ)).submatrix (Fin.castLE hk) (Fin.castLE hk)).det
  rw [hm']
  exact hP.det_pos

end HermiteSVP.Precision
