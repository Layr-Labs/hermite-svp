import SvpHexQR
import HexLLLTheory.Reduction

/-! Hex's native reducer as an offline preprocessing witness. -/

open Matrix InnerProductSpace
open scoped Matrix RealInnerProductSpace

namespace HermiteSVP.Precision

/-- Fix the exact native parameters used by the bit-cap proof. -/
def hexReduced {t : ℕ} (b : Hex.Matrix ℤ t t) (ht : 0 < t) : Hex.Matrix ℤ t t :=
  Hex.lllNative b (99 / 100) (by norm_num) (by norm_num) ht

theorem hexReduced_witness {t : ℕ} (b : Hex.Matrix ℤ t t) (ht : 0 < t)
    (hind : b.independent) (hdet : (hexColumns b).det ≠ 0) :
    Hex.isLLLReduced (hexReduced b ht) (99 / 100) (1 / 2) ∧
      ∃ U : Basis t, hexColumns b * U = hexColumns (hexReduced b ht) ∧ |(U.det : ℝ)| = 1 := by
  refine ⟨Hex.lllNative_isLLLReduced b _ _ _ _ hind, ?_⟩
  apply unimodular_of_same_integer_lattice _ _ hdet
  intro w
  rw [← hex_memLattice_iff, ← hex_memLattice_iff]
  exact (Hex.lllNative_memLattice_iff b _ _ _ _ _).symm

/-- The reduced basis returned by Hex yields the hypotheses of #151 for
an arbitrary full-rank integer matrix before it is rounded to the cap. -/
theorem transfer_hex_integer {t n W S a d : ℕ} {image : Riscv.Image}
    (cert : RiscvPrefixCertificate n image W S a d) (ht : 0 < t) (htn : t ≤ n)
    (A : Basis t) (hA : A.det ≠ 0) :
    ∃ v ∈ realColumnLattice (castBasis A), v ≠ 0 ∧
      ‖v‖ ≤ (101 / 100) * ((a : ℝ) / (d : ℝ)) * rootDet |(castBasis A).det| t := by
  let b : Hex.Matrix ℤ t t := HexMatrixTheory.matrixEquiv.symm Aᵀ
  have hb : hexColumns b = A := by simp [b, hexColumns]
  have hd : (hexColumns b).det ≠ 0 := by rwa [hb]
  obtain ⟨hred, U, hU, hUn⟩ := hexReduced_witness b ht (Hex.GramSchmidt.Int.independent_of_det_positive b
      (fun k hk _ => hex_prefix_gram_det_pos b hd k hk)) hd
  let c := hexReduced b ht
  have hd' : (castBasis (hexColumns c)).det ≠ 0 := by
    have hdet := congrArg Matrix.det hU
    rw [Matrix.det_mul] at hdet
    rw [castBasis_det]
    have hU0 : U.det ≠ 0 := by
      intro hz
      rw [hz, Int.cast_zero, abs_zero] at hUn
      norm_num at hUn
    have hc : (hexColumns c).det ≠ 0 := (hdet ▸ mul_ne_zero hd hU0)
    exact_mod_cast hc
  obtain ⟨Q, R, hQ, hQR, htri, hpos, hsize, hlov⟩ := hex_triangular_of_reduced c hd' hred
  have hfac : castBasis A * castBasis U = Q * R := by
    rw [hQR, ← hU, hb]
    exact (Matrix.map_mul (f := Int.castRingHom ℝ)).symm
  exact transfer_of_lll_factorization cert ht htn (castBasis A) Q R U hQ hUn hfac
    htri hpos hsize hlov

/-- A benchmark prefix certificate implies the relaxed determinant-relative
bound on every nonsingular rational basis, via Hex's native preprocessor. -/
theorem transfer_hex_rational {t n W S a d : ℕ} {image : Riscv.Image}
    (cert : RiscvPrefixCertificate n image W S a d) (ht : 0 < t) (htn : t ≤ n)
    (B : Matrix (Fin t) (Fin t) ℚ) (hB : B.det ≠ 0) :
    let C : Square t := B.map (fun x : ℚ => (x : ℝ))
    ∃ v ∈ realColumnLattice C, v ≠ 0 ∧
      ‖v‖ ≤ (101 / 100) * ((a : ℝ) / (d : ℝ)) * rootDet |C.det| t := by
  let C : Square t := B.map (fun x : ℚ => (x : ℝ))
  change ∃ v ∈ realColumnLattice C, v ≠ 0 ∧
    ‖v‖ ≤ (101 / 100) * ((a : ℝ) / (d : ℝ)) * rootDet |C.det| t
  obtain ⟨s, A, hs, hscale⟩ := clear_denominators B
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hC : C.det ≠ 0 := by
    have hcast : C.det = (B.det : ℝ) := ((Rat.castHom ℝ).map_det B).symm
    rw [hcast]
    exact_mod_cast hB
  have hA : A.det ≠ 0 := by
    have h : (castBasis A).det ≠ 0 := by
      rw [hscale, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ hs'.ne') hC
    intro he
    exact h (by rw [castBasis_det, he, Int.cast_zero])
  have hshort := transfer_hex_integer cert ht htn A hA
  rw [hscale] at hshort
  exact transfer_from_positive_scale ht C hs' hshort

/--
info: 'HermiteSVP.Precision.transfer_hex_rational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms transfer_hex_rational

end HermiteSVP.Precision
