import Submission.Gauss
import Submission.GammaPell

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
    norm (ofBasis basis).u ≤ maxColNorm ∧ norm (ofBasis basis).v ≤ maxColNorm := by
  have width : riscvDimensionEntryBits p = 17 := by interval_cases p <;> rfl
  have entry (i j : Fin 2) : basis i j ^ 2 ≤ (131071 : Int) ^ 2 := by
    have fits := input.2 i j
    rw [width] at fits
    change (basis i j).natAbs < 131072 at fits
    have absolute : |basis i j| ≤ (131071 : Int) := by
      have : ((basis i j).natAbs : Int) ≤ 131071 := by omega
      rwa [Int.natCast_natAbs] at this
    have nonnegative := abs_nonneg (basis i j)
    have square : |basis i j| ^ 2 = basis i j ^ 2 := sq_abs _
    nlinarith
  have a := entry 0 0
  have b := entry 0 1
  have c := entry 1 0
  have d := entry 1 1
  unfold norm ofBasis maxColNorm
  constructor <;> nlinarith

theorem ofBasis_col_norms_lt {p : Nat} (positive : 0 < p) (hp : p ≤ 2)
    (basis : Basis 2) (input : RiscvDimensionInput p basis) :
    norm (ofBasis basis).u < 2 ^ 35 ∧ norm (ofBasis basis).v < 2 ^ 35 := by
  have h := ofBasis_col_norms positive hp basis input
  unfold maxColNorm at h
  omega

theorem ofBasis_bounded {p : Nat} (positive : 0 < p) (hp : p ≤ 2)
    (basis : Basis 2) (input : RiscvDimensionInput p basis) : Bounded (ofBasis basis) := by
  have h := ofBasis_col_norms_lt positive hp basis input
  unfold Bounded total
  omega

/-- The integer Gauss result meets the strictly tighter `dim-2` integer Hermite bound
    `151232273264067/140737488355328` (`1.0745699318026922`, 58,688 binary64 ULPs below `#1` `cc8b7bd2`). -/
theorem reduced_short (basis : Basis 2) (input : RiscvDimensionInput 2 basis) (result : Pair)
    (spec : ReducedFrom (swap (ofBasis basis)) result)
    (hcap : norm (swap (ofBasis basis)).u ≤ maxColNorm) :
    HermiteShortVector 151232273264067 140737488355328 basis (toVector result.u) := by
  have nonzero : basis.det ≠ 0 := input.1
  have determinant : |det result| = |basis.det| := by
    calc |det result| = |det (swap (ofBasis basis))| := spec.determinant
      _ = |det (ofBasis basis)| := by rw [det_swap, abs_neg]
      _ = |basis.det| := congrArg abs (ofBasis_det basis)
  have resultNonzero : det result ≠ 0 := by
    intro zero
    rw [zero, abs_zero] at determinant
    exact nonzero (abs_eq_zero.mp determinant.symm)
  have positive := norm_pos result resultNonzero
  have inLatU : InSpan (ofBasis basis) result.u :=
    inSpan_trans (spans_swap (ofBasis basis)) spec.lattice.1
  have inLatV : InSpan (ofBasis basis) result.v :=
    inSpan_trans (spans_swap (ofBasis basis)) spec.lattice.2
  refine ⟨?_, toVector_inLattice basis result.u inLatU, ?_⟩
  · intro zero
    have hx := congrFun zero 0
    have hy := congrFun zero 1
    simp only [toVector, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hx hy
    unfold norm at positive
    rw [hx, hy] at positive
    norm_num at positive
  · have uCap : norm result.u ≤ maxColNorm := spec.uDecreased.trans hcap
    have entrySq (i j : Fin 2) : basis i j ^ 2 ≤ 17179607041 := by
      have fits := input.2 i j
      change (basis i j).natAbs < 131072 at fits
      have h1 : -(131072 : Int) < basis i j ∧ basis i j < 131072 := by omega
      nlinarith [h1.1, h1.2]
    rcases inLatU with ⟨al, be, hux, huy⟩
    rcases inLatV with ⟨ga, de, hvx, hvy⟩
    simp only [ofBasis] at hux huy hvx hvy
    have hdetEq : det result = (al * de - be * ga) * basis.det := by
      simp only [det, Matrix.det_fin_two]
      rw [hux, huy, hvx, hvy]; ring
    have huni : al * de - be * ga = 1 ∨ al * de - be * ga = -1 := by
      have habs : |al * de - be * ga| * |basis.det| = 1 * |basis.det| := by
        rw [← abs_mul, ← hdetEq, determinant, one_mul]
      have h1 : |al * de - be * ga| = 1 :=
        mul_right_cancel₀ (abs_ne_zero.mpr nonzero) habs
      rcases abs_eq (by norm_num : (0 : Int) ≤ 1) |>.mp h1 with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hlo : -(result.u.x ^ 2 + result.u.y ^ 2) ≤ 2 * (result.u.x * result.v.x + result.u.y * result.v.y) := by
      have h := spec.angle
      simp only [dot, norm] at h
      have habs : |2 * (result.u.x * result.v.x + result.u.y * result.v.y)| ≤ result.u.x ^ 2 + result.u.y ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Int) ≤ 2)]; exact h
      exact (abs_le.mp habs).1
    have hhi : 2 * (result.u.x * result.v.x + result.u.y * result.v.y) ≤ result.u.x ^ 2 + result.u.y ^ 2 := by
      have h := spec.angle
      simp only [dot, norm] at h
      have habs : |2 * (result.u.x * result.v.x + result.u.y * result.v.y)| ≤ result.u.x ^ 2 + result.u.y ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Int) ≤ 2)]; exact h
      exact (abs_le.mp habs).2
    have bound := HermiteSVP.WorldRecord.gamma_bound_int_pell
      (entrySq 0 0) (entrySq 1 0) (entrySq 0 1) (entrySq 1 1)
      hux huy hvx hvy huni positive uCap spec.order hlo hhi
    have hdetB : basis 0 0 * basis 1 1 - basis 0 1 * basis 1 0 = basis.det := by
      simp [Matrix.det_fin_two]
    rw [hdetB] at bound
    have boundReal : (140737488355328 : ℝ) ^ 2 * (norm result.u : ℝ) ≤
        (151232273264067 : ℝ) ^ 2 * |(basis.det : ℝ)| := by
      unfold norm
      exact_mod_cast bound
    have sqrtBound : Real.sqrt (norm result.u : ℝ) ≤
        ((151232273264067 : ℝ) / 140737488355328) * Real.sqrt |(basis.det : ℝ)| := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have square := Real.sq_sqrt (abs_nonneg (basis.det : ℝ))
      nlinarith
    unfold HermiteLengthBound
    rw [toVector_norm]
    simpa only [Nat.cast_ofNat, Int.cast_abs, Real.sqrt_eq_rpow, one_div] using sqrtBound

theorem one_short (basis : Basis 1) (nonzero : basis.det ≠ 0) :
    HermiteShortVector 151232273264067 140737488355328 basis (fun i => basis i 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro zero
    have entry := congrFun zero 0
    apply nonzero
    simpa only [Matrix.det_fin_one, Pi.zero_apply] using entry
  · refine ⟨fun _ => 1, fun i => ?_⟩
    simp
  · have nonnegative := abs_nonneg (basis 0 0 : ℝ)
    simp only [HermiteLengthBound, squaredNorm, Fin.sum_univ_one, Int.cast_pow,
      Nat.cast_one, inv_one, Real.rpow_one, Matrix.det_fin_one,
      Real.sqrt_sq_eq_abs, Nat.cast_ofNat]
    nlinarith

end HermiteSVP.Gauss
