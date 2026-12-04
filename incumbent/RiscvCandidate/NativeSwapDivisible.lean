import RiscvCandidate.NativeSwapStored
import RiscvCandidate.LLLNormBounds
import RiscvCandidate.HexGramSchmidtTheory.Update
import RiscvCandidate.HexLLLTheory.ReductionInvariant

/-! The divisions performed by the native adjacent swap are exact. -/
namespace HermiteSVP.RiscvCandidate.NativeSwap
open Hex Hex.Internal MainLovasz
variable {n : Nat}

theorem swap_divisible (s : LLLState n n) (valid : s.Valid) (independent : s.b.independent)
    (k : Fin n) (positive : 0 < k.val) :
    (pivotDeterminant s k : Int) ∣ numerator s k ∧
    ∀ i : Fin n, k.val < i.val →
      (pivotDeterminant s k : Int) ∣ (previousDeterminant s k : Int) * (s.ν.getRow i).get k +
        pivotCoefficient s k * (s.ν.getRow i).get (previousRow k) ∧
      (pivotDeterminant s k : Int) ∣ (nextDeterminant s k : Int) * (s.ν.getRow i).get (previousRow k) -
        pivotCoefficient s k * (s.ν.getRow i).get k := by
  have pos := stored_gram_positive s valid independent ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  have hdet : GramSchmidt.Int.gramDet s.b k.val (Nat.le_of_lt k.isLt) ≠ 0 := by
    rw [← valid.d_eq _ (Nat.lt_succ_of_lt k.isLt)]; omega
  have ePivot : (pivotDeterminant s k : Int) = GramSchmidt.Int.adjacentSwapDenom s.b k := by
    unfold pivotDeterminant GramSchmidt.Int.adjacentSwapDenom; rw [valid.d_eq]
  have ePrev : (previousDeterminant s k : Int) =
      ((GramSchmidt.Int.gramDet s.b (GramSchmidt.prevRow k positive).val
        (Nat.le_of_lt (GramSchmidt.prevRow k positive).isLt) : Nat) : Int) := by
    unfold previousDeterminant; rw [valid.d_eq]; rfl
  have eNext : (nextDeterminant s k : Int) =
      ((GramSchmidt.Int.gramDet s.b (k.val + 1) (Nat.succ_le_of_lt k.isLt) : Nat) : Int) := by
    unfold nextDeterminant; rw [valid.d_eq]
  have eCoeff : ∀ (i j : Fin n), j.val < i.val → (s.ν.getRow i).get j =
      GramSchmidt.entry (GramSchmidt.Int.scaledCoeffs s.b) i j := by
    intro i j h
    exact valid.ν_eq i.val j.val i.isLt j.isLt h
  have ePivotCoeff : pivotCoefficient s k = GramSchmidt.Int.adjacentSwapPivotCoeff s.b k positive := by
    unfold pivotCoefficient GramSchmidt.Int.adjacentSwapPivotCoeff
    exact eCoeff k (previousRow k) (by simp [previousRow]; omega)
  refine ⟨?_, fun i hi => ⟨?_, ?_⟩⟩
  · have h := GramSchmidt.Int.adjacentSwap_gramDetNumerator_dvd s.b k positive hdet
    unfold GramSchmidt.Int.adjacentSwapGramDetNumerator at h
    rw [ePivot]; unfold numerator
    rw [eNext, ePrev, ePivotCoeff, ← pow_two]; exact h
  · have h := GramSchmidt.Int.adjacentSwap_scaledCoeffAbovePrevNumerator_dvd s.b k positive i hi hdet
    unfold GramSchmidt.Int.adjacentSwapScaledCoeffAbovePrevNumerator at h
    rw [ePivot, ePrev, ePivotCoeff, eCoeff i k hi,
      eCoeff i (previousRow k) (by simp [previousRow]; omega)]
    exact h
  · have h := GramSchmidt.Int.adjacentSwap_scaledCoeffAboveCurrNumerator_dvd s.b k positive i hi hdet
    unfold GramSchmidt.Int.adjacentSwapScaledCoeffAboveCurrNumerator at h
    rw [ePivot, eNext, ePivotCoeff, eCoeff i k hi,
      eCoeff i (previousRow k) (by simp [previousRow]; omega)]
    exact h

theorem values_swap_divisible (s : LLLState n n) (valid : s.Valid) (independent : s.b.independent)
    (k : Fin n) (positive : 0 < k.val) :
    (valuesOf s).determinant k.val ∣ MainSwap.numerator (valuesOf s) k.val ∧
    ∀ r, k.val < r → r < n →
      (valuesOf s).determinant k.val ∣ (valuesOf s).determinant (k.val-1)*(valuesOf s).coefficient r k.val+
        (valuesOf s).coefficient k.val (k.val-1)*(valuesOf s).coefficient r (k.val-1) ∧
      (valuesOf s).determinant k.val ∣ (valuesOf s).determinant (k.val+1)*(valuesOf s).coefficient r (k.val-1)-
        (valuesOf s).coefficient k.val (k.val-1)*(valuesOf s).coefficient r k.val := by
  have native := swap_divisible s valid independent k positive
  have eD : (valuesOf s).determinant k.val = (pivotDeterminant s k : Int) :=
    values_determinant s ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩
  have eN : (valuesOf s).determinant (k.val+1) = (nextDeterminant s k : Int) :=
    values_determinant s ⟨k.val+1,Nat.succ_lt_succ k.isLt⟩
  have eP : (valuesOf s).determinant (k.val-1) = (previousDeterminant s k : Int) :=
    values_determinant s ⟨k.val-1,Nat.lt_succ_of_lt (previousRow k).isLt⟩
  have eB : (valuesOf s).coefficient k.val (k.val-1) = pivotCoefficient s k :=
    values_coefficient s k (previousRow k)
  refine ⟨?_, fun r hr hn => ?_⟩
  · rw [numerator_values, eD]; exact native.1
  · have later := native.2 ⟨r, hn⟩ hr
    have eA : (valuesOf s).coefficient r k.val = (s.ν.getRow ⟨r, hn⟩).get k :=
      values_coefficient s ⟨r, hn⟩ k
    have eC : (valuesOf s).coefficient r (k.val-1) = (s.ν.getRow ⟨r, hn⟩).get (previousRow k) :=
      values_coefficient s ⟨r, hn⟩ (previousRow k)
    rw [eD, eN, eP, eB, eA, eC]
    exact later

theorem reduced_swap_divisible (s : LLLState n n) (valid : s.Valid) (independent : s.b.independent)
    (k : Fin n) (positive : 0 < k.val) :
    let reduced := s.sizeReduce k.val
    (valuesOf reduced).determinant k.val ∣ MainSwap.numerator (valuesOf reduced) k.val ∧
    ∀ r, k.val < r → r < n →
      (valuesOf reduced).determinant k.val ∣ (valuesOf reduced).determinant (k.val-1)*(valuesOf reduced).coefficient r k.val+
        (valuesOf reduced).coefficient k.val (k.val-1)*(valuesOf reduced).coefficient r (k.val-1) ∧
      (valuesOf reduced).determinant k.val ∣ (valuesOf reduced).determinant (k.val+1)*(valuesOf reduced).coefficient r (k.val-1)-
        (valuesOf reduced).coefficient k.val (k.val-1)*(valuesOf reduced).coefficient r k.val := by
  intro reduced
  have valid' : reduced.Valid := LLLState.sizeReduce_valid s k.val valid
  exact values_swap_divisible reduced valid'
    (LLLState.sizeReduce_independent s k.val independent valid valid') k positive

end HermiteSVP.RiscvCandidate.NativeSwap
