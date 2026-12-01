import RiscvCandidate.LLLSizeBounds
import RiscvCandidate.ArrayElimination
import RiscvCandidate.HexBareissTheory.Bareiss

namespace HermiteSVP.RiscvCandidate

open Hex Hex.Internal

local instance : Lean.Grind.CommRing Int := CommRing.toGrindCommRing Int
local instance : Lean.Grind.Ring Int := (CommRing.toGrindCommRing Int).toRing
set_option maxHeartbeats 1200000

/-- The fraction-free elimination used by the image, packaged in the native
state format after all coefficient columns have been recorded. -/
def eliminationInitialState {n m : Nat} (basis : Hex.Matrix Int n m) : LLLState n m :=
  let rows := GramSchmidt.Int.scaledCoeffRows basis
  { b := basis
    ν := GramSchmidt.Int.rowsToMatrix rows n
    d := GramSchmidt.Int.gramDetVecFromScaledCoeffRows rows }

/-- The executable elimination and the native Schur initialization produce
exactly the same basis, scaled coefficients, and Gram determinants. -/
theorem eliminationInitialState_eq {n m : Nat} (basis : Hex.Matrix Int n m) :
    eliminationInitialState basis = LLLState.ofBasis basis := by
  have coeffs : GramSchmidt.Int.rowsToMatrix (GramSchmidt.Int.scaledCoeffRows basis) n =
      GramSchmidt.Int.rowsToMatrix (GramSchmidt.Int.scaledCoeffRowsSchur basis) n := by
    apply Hex.Matrix.ext_getElem
    intro i j
    simp only [GramSchmidt.Int.rowsToMatrix, Hex.Matrix.getElem_ofFn]
    exact (GramSchmidt.Int.getArrayEntry_scaledCoeffRowsSchur_eq basis
      (GramSchmidt.Int.StepWitness.ofGram basis) i.val j.val).symm
  have ds : (GramSchmidt.Int.gramDetVecFromScaledCoeffRows (n := n)
      (GramSchmidt.Int.scaledCoeffRows basis)) =
      GramSchmidt.Int.gramDetVecFromScaledCoeffRows (n := n)
        (GramSchmidt.Int.scaledCoeffRowsSchur basis) := by
    ext i hi
    cases i with
    | zero => simp [GramSchmidt.Int.gramDetVecFromScaledCoeffRows]
    | succ j =>
      simp only [GramSchmidt.Int.gramDetVecFromScaledCoeffRows, _root_.Vector.getElem_ofFn]
      rw [GramSchmidt.Int.getArrayEntry_scaledCoeffRowsSchur_eq basis
        (GramSchmidt.Int.StepWitness.ofGram basis) j j]
  simpa only [eliminationInitialState, LLLState.ofBasis, GramSchmidt.Int.data, coeffs, ds]

/-- All positive leading Gram determinants rule out singular branches in
every initialization prefix. -/
theorem elimination_gram_invariant {n m : Nat} (basis : Hex.Matrix Int n m)
    (independent : basis.independent) (fuel : Nat) :
    HexMatrixTheory.BareissNoPivotInvariant (Hex.Matrix.gramMatrix basis)
      (Hex.Matrix.noPivotLoop fuel (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis))) := by
  apply HexMatrixTheory.noPivotLoop_invariant Int.mul_ediv_cancel _ fuel _
    (HexMatrixTheory.bareissNoPivotInvariant_initial _)
  intro k _
  rw [← GramSchmidt.leadingGramMatrixInt_eq_principalSubmatrix_gram, HexMatrixTheory.det_eq]
  have hd := GramSchmidt.Int.leadingGramMatrixInt_det_eq_gramDet_int basis (k.val + 1)
    (Nat.succ_le_of_lt k.isLt)
  rw [native_hex_det_eq] at hd
  rw [hd, Int.ofNat_eq_natCast]
  have hp := GramSchmidt.Int.gramDet_pos basis independent (k.val + 1)
    (Nat.succ_le_of_lt k.isLt) (by omega)
  omega

/-- Every coefficient captured from a live elimination column is the
corresponding coefficient stored by native LLL. -/
theorem elimination_column_eq {n m : Nat} (basis : Hex.Matrix Int n m)
    (independent : basis.independent) (k : Fin n) (i : Fin n) (hki : k.val ≤ i.val) :
    (Hex.Matrix.noPivotLoop k.val (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis))).matrix[i][k] =
      ((LLLState.ofBasis basis).ν.getRow i).get k := by
  have regular := (elimination_gram_invariant basis independent k.val).singular_none
  have h := GramSchmidt.Int.getArrayEntry_scaledCoeffRowsSchur_eq_noPivotLoop_of_nonsing
    basis (GramSchmidt.Int.StepWitness.ofGram basis) k.val k.isLt regular
  have eq : GramSchmidt.Int.getArrayEntry (GramSchmidt.Int.scaledCoeffRowsSchur basis) i.val k.val =
      (Hex.Matrix.noPivotLoop k.val (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis))).matrix[i][k] := by
    rcases eq_or_lt_of_le hki with equal | smaller
    · have same : i = k := Fin.ext equal.symm
      subst i
      exact h.1
    · exact h.2 i.val smaller i.isLt
  rw [← eq, ← GramSchmidt.Int.scaledCoeffs_entry_eq_getArrayEntry basis i k]
  rfl

/-- The signed pivot copied to `d[k+1]` is positive on every full-rank input. -/
theorem elimination_pivot_positive {n m : Nat} (basis : Hex.Matrix Int n m)
    (independent : basis.independent) (k : Fin n) :
    0 < (Hex.Matrix.noPivotLoop k.val
      (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis))).matrix[k][k] := by
  rw [elimination_column_eq basis independent k k (by omega)]
  change 0 < GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs basis) k k
  rw [GramSchmidt.Int.scaledCoeffs_diag basis k.val k.isLt, Int.ofNat_eq_natCast]
  have hp := GramSchmidt.Int.gramDet_pos basis independent (k.val + 1)
    (Nat.succ_le_of_lt k.isLt) (by omega)
  omega

/-- Every bordered Gram minor has the same elementary determinant bound;
its selected row and column sets need not agree. -/
theorem bordered_gram_det_bound {n : Nat} (nle : n ≤ 8) (basis : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (k : Nat) (hk : k < n) (i j : Fin n) :
    |Hex.Matrix.det (Hex.Matrix.borderedMinor (Hex.Matrix.gramMatrix basis) k hk i j)|
      ≤ (2 : Int) ^ (38 * (k + 1)) := by
  have gramBound (a c : Fin n) : |(Hex.Matrix.gramMatrix basis)[a][c]| ≤ (2 : Int) ^ 35 := by
    have h := initial_gram_entry_bound nle basis fits a c
    have read : GramSchmidt.Int.getArrayEntry (GramSchmidt.Int.gramRows basis) a.val c.val =
        (Hex.Matrix.gramMatrix basis)[a][c] := by
      rw [Hex.Matrix.getElem_gramMatrix]
      simp [GramSchmidt.Int.getArrayEntry, GramSchmidt.Int.gramRows]
    rw [read] at h
    have hc : ((Hex.Matrix.gramMatrix basis)[a][c]).natAbs ≤ 2 ^ 35 := h
    simpa only [Int.natCast_natAbs] using
      (show (((Hex.Matrix.gramMatrix basis)[a][c]).natAbs : Int) ≤ (2 : Int) ^ 35 by
        exact_mod_cast hc)
  have entryBound (a c : Fin (k + 1)) :
      |HexMatrixTheory.matrixEquiv
        (Hex.Matrix.borderedMinor (Hex.Matrix.gramMatrix basis) k hk i j) a c| ≤ (2 : Int) ^ 35 := by
    rw [HexMatrixTheory.matrixEquiv_apply]
    simp only [Hex.Matrix.borderedMinor, Hex.Matrix.getElem_ofFn]
    convert gramBound
      (if hr : a.val < k then ⟨a.val, Nat.lt_trans hr hk⟩ else i)
      (if hc : c.val < k then ⟨c.val, Nat.lt_trans hc hk⟩ else j) using 1
    simp only [Hex.Matrix.getElem_pair_eq_nested]
  have detBound := Matrix.det_le (abv := AbsoluteValue.abs) entryBound
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at detBound
  rw [HexMatrixTheory.det_eq]
  calc
    _ ≤ (k + 1).factorial * ((2 : Int) ^ 35) ^ (k + 1) := by simpa using detBound
    _ ≤ (8 : Int) ^ (k + 1) * ((2 : Int) ^ 35) ^ (k + 1) :=
      mul_le_mul_of_nonneg_right (factorial_le_eight_pow (k + 1) (by omega)) (by positivity)
    _ = (2 : Int) ^ (38 * (k + 1)) := by rw [← mul_pow, pow_mul]; norm_num

private theorem bordered_det_congr {n : Nat} (matrix : Hex.Matrix Int n n)
    (a b : Nat) (ha : a < n) (hb : b < n) (i j : Fin n) (same : a = b) :
    Hex.Matrix.det (Hex.Matrix.borderedMinor matrix a ha i j) =
      Hex.Matrix.det (Hex.Matrix.borderedMinor matrix b hb i j) := by
  cases same
  rfl

/-- All trailing values read by initialization fit 304 magnitude bits. -/
theorem elimination_trailing_bound {n : Nat} (nle : n ≤ 8) (basis : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (k : Nat) (hk : k < n) (i j : Fin n)
    (hki : k ≤ i.val) (hkj : k ≤ j.val) :
    ((Hex.Matrix.noPivotLoop k
      (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis))).matrix[i][j]).natAbs ≤ 2 ^ 304 := by
  have invariant := elimination_gram_invariant basis independent k
  have step : (Hex.Matrix.noPivotLoop k
      (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis))).step = k := by
    simpa only [Hex.Matrix.noPivotInitialState, Nat.zero_add] using
      Hex.Matrix.noPivotLoopWith_step_eq_add_of_singularStep_none
        (quot := Hex.Matrix.exactDiv) k
        (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis)) rfl
        (show 0 + k + 1 ≤ n by omega) invariant.singular_none
  have entry := invariant.trailing_eq (by omega) i j (by omega) (by omega)
  have entry' : (Hex.Matrix.noPivotLoop k
      (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis))).matrix[i][j] =
      Hex.Matrix.det (Hex.Matrix.borderedMinor (Hex.Matrix.gramMatrix basis) k hk i j) := by
    exact entry.trans (bordered_det_congr _ _ k _ hk i j step)
  rw [entry']
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  exact (bordered_gram_det_bound nle basis fits k hk i j).trans
    (by exact_mod_cast (Nat.pow_le_pow_right (n := 2) (by decide)
      (show 38 * (k + 1) ≤ 304 by omega)))


/-- Before the final column is copied, the exact elimination counter equals
its number of completed sweeps. -/
theorem elimination_step_eq {n m : Nat} (basis : Hex.Matrix Int n m)
    (independent : basis.independent) (k : Nat) (hk : k < n) :
    (Hex.Matrix.noPivotLoop k
      (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis))).step = k := by
  have regular := (elimination_gram_invariant basis independent k).singular_none
  simpa only [Hex.Matrix.noPivotInitialState, Nat.zero_add] using
    Hex.Matrix.noPivotLoopWith_step_eq_add_of_singularStep_none
      (quot := Hex.Matrix.exactDiv) k
      (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis)) rfl
      (show 0 + k + 1 ≤ n by omega) regular

private theorem principal_det_congr {n : Nat} (matrix : Hex.Matrix Int n n)
    (a b : Nat) (ha : a ≤ n) (hb : b ≤ n) (same : a = b) :
    Hex.Matrix.det (Hex.Matrix.principalSubmatrix matrix a ha) =
      Hex.Matrix.det (Hex.Matrix.principalSubmatrix matrix b hb) := by
  cases same
  rfl

/-- The denominator used by the image equals the previous positive leading
Gram determinant, including the initial denominator 1. -/
theorem elimination_previous_eq {n m : Nat} (basis : Hex.Matrix Int n m)
    (independent : basis.independent) (k : Nat) (hk : k < n) :
    (Hex.Matrix.noPivotLoop k
      (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis))).prevPivot =
      (GramSchmidt.Int.gramDet basis k hk.le : Int) := by
  have invariant := elimination_gram_invariant basis independent k
  have step := elimination_step_eq basis independent k hk
  calc
    _ = Hex.Matrix.det (Hex.Matrix.principalSubmatrix (Hex.Matrix.gramMatrix basis)
        _ invariant.step_le) := invariant.prevPivot_eq
    _ = Hex.Matrix.det (Hex.Matrix.principalSubmatrix (Hex.Matrix.gramMatrix basis) k hk.le) :=
      principal_det_congr _ _ k _ hk.le step
    _ = (GramSchmidt.Int.gramDet basis k hk.le : Int) := by
      rw [← GramSchmidt.leadingGramMatrixInt_eq_principalSubmatrix_gram, HexMatrixTheory.det_eq]
      have h := GramSchmidt.Int.leadingGramMatrixInt_det_eq_gramDet_int basis k hk.le
      rw [native_hex_det_eq] at h
      simpa only [Int.ofNat_eq_natCast] using h

/-- The actual array prefix has counter `k`, positive bounded divisor,
positive pivot, and bounded active matrix entries. -/
theorem elimination_array_bounds {n : Nat} (nle : n ≤ 8) (basis : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (k : Nat) (hk : k < n) :
    let a := eliminationArrayPrefix basis k
    a.step = k ∧ 0 < a.prevPivot ∧ a.prevPivot.natAbs ≤ 2 ^ 304 ∧
      0 < GramSchmidt.Int.getArrayEntry a.matrix k k ∧
      (∀ i j : Fin n, k ≤ i.val → k ≤ j.val →
        (GramSchmidt.Int.getArrayEntry a.matrix i.val j.val).natAbs ≤ 2 ^ 304) := by
  have invariant := elimination_gram_invariant basis independent k
  obtain ⟨step, entries, previous, _size, _rowSize⟩ :=
    elimination_prefix_matches basis k hk invariant.singular_none
  have prev : (eliminationArrayPrefix basis k).prevPivot =
      (GramSchmidt.Int.gramDet basis k hk.le : Int) :=
    previous.trans (elimination_previous_eq basis independent k hk)
  have prevPositive : 0 < (eliminationArrayPrefix basis k).prevPivot := by
    rw [prev]
    rcases Nat.eq_zero_or_pos k with zero | positive
    · subst k; simp [GramSchmidt.Int.gramDet_zero]
    · exact_mod_cast GramSchmidt.Int.gramDet_pos basis independent k hk.le positive
  have read (i j : Fin n) :
      GramSchmidt.Int.getArrayEntry (eliminationArrayPrefix basis k).matrix i.val j.val =
        (Hex.Matrix.noPivotLoop k (Hex.Matrix.noPivotInitialState (Hex.Matrix.gramMatrix basis))).matrix[i][j] := by
    rw [← entries]
    simp only [GramSchmidt.Int.rowsToMatrix, Hex.Matrix.getElem_ofFn]
  refine ⟨step.trans (elimination_step_eq basis independent k hk), prevPositive, ?_, ?_, ?_⟩
  · rw [prev]
    change GramSchmidt.Int.gramDet basis k hk.le ≤ 2 ^ 304
    exact (native_gramDet_bound nle basis fits k hk.le).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [read ⟨k, hk⟩ ⟨k, hk⟩]
    exact elimination_pivot_positive basis independent ⟨k, hk⟩
  · intro i j hki hkj
    rw [read i j]
    exact elimination_trailing_bound nle basis fits independent k hk i j hki hkj

/-- Every big-integer expression in the image's initialization update has a
uniform magnitude cap, derived from the allowed input domain. -/
theorem elimination_temporary_bounds {n : Nat} (nle : n ≤ 8) (basis : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) (k : Nat) (hk : k < n) (i j : Fin n)
    (hki : k < i.val) (hkj : k < j.val) :
    let a := eliminationArrayPrefix basis k
    let pivot := GramSchmidt.Int.getArrayEntry a.matrix k k
    let value := GramSchmidt.Int.getArrayEntry a.matrix i.val j.val
    let left := GramSchmidt.Int.getArrayEntry a.matrix i.val k
    let right := GramSchmidt.Int.getArrayEntry a.matrix k j.val
    (pivot * value).natAbs ≤ 2 ^ 608 ∧ (left * right).natAbs ≤ 2 ^ 608 ∧
      (pivot * value - left * right).natAbs ≤ 2 ^ 609 ∧
      ((pivot * value - left * right) / a.prevPivot).natAbs ≤ 2 ^ 610 := by
  obtain ⟨_step, positive, _prevBound, _pivotPositive, bounds⟩ :=
    elimination_array_bounds nle basis fits independent k hk
  have first := mul_abs_pow_bound _ _ 304 304
    (bounds ⟨k, hk⟩ ⟨k, hk⟩ (Nat.le_refl k) (Nat.le_refl k)) (bounds i j hki.le hkj.le)
  have second := mul_abs_pow_bound _ _ 304 304
    (bounds i ⟨k, hk⟩ hki.le (Nat.le_refl k)) (bounds ⟨k, hk⟩ j (Nat.le_refl k) hkj.le)
  have numerator := add_abs_pow_bound _ (-(_ * _)) 608 first
    (by simpa only [Int.natAbs_neg] using second)
  simp only [← sub_eq_add_neg] at numerator
  refine ⟨first, second, numerator, ?_⟩
  have dcast : (((eliminationArrayPrefix basis k).prevPivot.toNat) : Int) =
      (eliminationArrayPrefix basis k).prevPivot := Int.toNat_of_nonneg positive.le
  have division := ediv_abs_le_add_one
    (GramSchmidt.Int.getArrayEntry (eliminationArrayPrefix basis k).matrix k k *
      GramSchmidt.Int.getArrayEntry (eliminationArrayPrefix basis k).matrix i.val j.val -
      GramSchmidt.Int.getArrayEntry (eliminationArrayPrefix basis k).matrix i.val k *
      GramSchmidt.Int.getArrayEntry (eliminationArrayPrefix basis k).matrix k j.val)
    (eliminationArrayPrefix basis k).prevPivot.toNat (by omega)
  rw [dcast] at division
  apply division.trans
  have bound := Nat.add_le_add_right numerator 1
  apply bound.trans
  rw [show 610 = 609 + 1 by decide, pow_succ]
  have : 0 < (2 : Nat) ^ 609 := by positivity
  omega

/-- All initialization multiply, subtract and divide values fit the same
8192-bit storage used by the remainder of the program. -/
theorem initialization_value_fits (value : Int) (bounded : value.natAbs ≤ 2 ^ 610) :
    value.natAbs < 2 ^ 8191 :=
  bounded.trans_lt (Nat.pow_lt_pow_right (by decide) (by decide))

end HermiteSVP.RiscvCandidate
