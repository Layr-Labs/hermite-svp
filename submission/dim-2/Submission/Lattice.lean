import Submission.Gauss

namespace HermiteSVP.Gauss

def ofBasis (basis : Basis 2) : Pair :=
  ⟨⟨basis 0 0, basis 1 0⟩, ⟨basis 0 1, basis 1 1⟩⟩

def toVector (u : Vec) : Vector 2 := ![u.x, u.y]

theorem ofBasis_det (basis : Basis 2) : det (ofBasis basis) = basis.det := by
  simp [ofBasis, det, Matrix.det_fin_two, mul_comm]

theorem toVector_norm (u : Vec) : squaredNorm (toVector u) = norm u := by
  simp [squaredNorm, toVector, Fin.sum_univ_two, norm]

theorem toVector_inLattice (basis : Basis 2) (u : Vec) (h : InSpan (ofBasis basis) u) :
    InLattice basis (toVector u) := by
  rcases h with ⟨a, b, hx, hy⟩
  refine ⟨![a, b], fun i => ?_⟩
  fin_cases i
  · simpa [toVector, Fin.sum_univ_two, ofBasis, mul_comm] using hx
  · simpa [toVector, Fin.sum_univ_two, ofBasis, mul_comm] using hy

theorem ofBasis_col_norms {p : Nat} (positive : 0 < p) (hp : p ≤ 2)
    (basis : Basis 2) (input : RiscvDimensionInput p basis) :
    norm (ofBasis basis).u < 2 ^ 35 ∧ norm (ofBasis basis).v < 2 ^ 35 := by
  have width : riscvDimensionEntryBits p = 17 := by interval_cases p <;> rfl
  have entry (i j : Fin 2) : basis i j ^ 2 < (131072 : Int) ^ 2 := by
    have fits := input.2 i j
    rw [width] at fits
    change (basis i j).natAbs < 131072 at fits
    have absolute : |basis i j| < (131072 : Int) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast fits
    have nonnegative := abs_nonneg (basis i j)
    have square : |basis i j| ^ 2 = basis i j ^ 2 := sq_abs _
    nlinarith
  have a := entry 0 0
  have b := entry 0 1
  have c := entry 1 0
  have d := entry 1 1
  unfold norm ofBasis
  constructor <;> nlinarith

theorem ofBasis_bounded {p : Nat} (positive : 0 < p) (hp : p ≤ 2)
    (basis : Basis 2) (input : RiscvDimensionInput p basis) : Bounded (ofBasis basis) := by
  have h := ofBasis_col_norms positive hp basis input
  unfold Bounded total
  omega

theorem ofBasis_measure_lt {p : Nat} (positive : 0 < p) (hp : p ≤ 2)
    (basis : Basis 2) (input : RiscvDimensionInput p basis) : measure (ofBasis basis) < 2 ^ 36 := by
  have bounded := ofBasis_bounded positive hp basis input
  have nonnegative := total_nonneg (ofBasis basis)
  unfold Bounded at bounded
  unfold measure
  omega

/-- The integer Gauss result meets the sharp binary64 two-dimensional Hermite condition. -/
theorem reduced_short (basis : Basis 2) (nonzero : basis.det ≠ 0) (result : Pair)
    (spec : ReducedFrom (ofBasis basis) result) :
    HermiteShortVector 87967528 81863009 basis (toVector result.u) := by
  have determinant : |det result| = |basis.det| := by
    simpa only [ofBasis_det] using spec.determinant
  have resultNonzero : det result ≠ 0 := by
    intro zero
    rw [zero, abs_zero] at determinant
    exact nonzero (abs_eq_zero.mp determinant.symm)
  have positive := norm_pos result resultNonzero
  refine ⟨?_, toVector_inLattice basis result.u spec.lattice.1, ?_⟩
  · intro zero
    have hx := congrFun zero 0
    have hy := congrFun zero 1
    simp only [toVector, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at hx hy
    unfold norm at positive
    rw [hx, hy] at positive
    norm_num at positive
  · have bound := reduced_length_tight result spec.order spec.angle spec.stopped
    rw [determinant] at bound
    have boundReal : (81863009 : ℝ) ^ 2 * (norm result.u : ℝ) ≤
        (87967528 : ℝ) ^ 2 * |(basis.det : ℝ)| := by
      exact_mod_cast bound
    have sqrtBound : Real.sqrt (norm result.u : ℝ) ≤
        ((87967528 : ℝ) / 81863009) * Real.sqrt |(basis.det : ℝ)| := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have square := Real.sq_sqrt (abs_nonneg (basis.det : ℝ))
      nlinarith
    unfold HermiteLengthBound
    rw [toVector_norm]
    simpa only [Nat.cast_ofNat, Int.cast_abs, Real.sqrt_eq_rpow, one_div] using sqrtBound

theorem one_short (basis : Basis 1) (nonzero : basis.det ≠ 0) :
    HermiteShortVector 87967528 81863009 basis (fun i => basis i 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro zero
    have entry := congrFun zero 0
    apply nonzero
    simpa only [Matrix.det_fin_one, Pi.zero_apply] using entry
  · refine ⟨fun _ => 1, fun i => ?_⟩
    simp [Fin.sum_univ_one]
  · have nonnegative := abs_nonneg (basis 0 0 : ℝ)
    simp only [HermiteLengthBound, squaredNorm, Fin.sum_univ_one, Int.cast_pow,
      Nat.cast_one, inv_one, Real.rpow_one, Matrix.det_fin_one, Int.cast_abs,
      Real.sqrt_sq_eq_abs, Nat.cast_ofNat]
    nlinarith

end HermiteSVP.Gauss
