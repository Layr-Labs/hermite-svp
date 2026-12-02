import RiscvCandidate.LimbAddSub
import RiscvCandidate.ShiftCanonical

namespace HermiteSVP.RiscvCandidate.ProgramDivBody.Inplace

/-- Only the low divisor-width limbs need updating. The restored remainder
is below the divisor, so its complete value is determined modulo that width. -/
theorem low_subtraction (left right : List Nat)
    (orderedLength : right.length ≤ left.length)
    (hl : ValidLimbs left) (hr : ValidLimbs right)
    (ordered : limbValue right ≤ limbValue left)
    (small : limbValue left < 2 * limbValue right) :
    let output := (subLimbs (left.take right.length) right 0).1
    ValidLimbs output ∧ output.length = right.length ∧
      limbValue output = limbValue left - limbValue right := by
  let low := left.take right.length
  let high := left.drop right.length
  let width := limbBase ^ right.length
  let borrow := (subLimbs low right 0).2
  let output := (subLimbs low right 0).1
  have lowLength : low.length = right.length := by
    simp [low, Nat.min_eq_left orderedLength]
  have lowValid : ValidLimbs low := fun d member => hl d (List.mem_of_mem_take member)
  obtain ⟨valid, length, borrowBound, formula⟩ :=
    subLimbs_correct low right 0 lowLength lowValid hr (by decide)
  change ValidLimbs output ∧ output.length = right.length ∧ _
  have outputLength : output.length = right.length := length.trans lowLength
  refine ⟨valid, outputLength, ?_⟩
  have split : limbValue left = limbValue low + width * limbValue high := by
    have expanded := limbValue_append low high
    have concatenated : low ++ high = left := List.take_append_drop _ _
    rw [concatenated, lowLength] at expanded
    exact expanded
  have eq : limbValue output + limbValue right = limbValue low + width * borrow := by
    simpa only [Nat.add_zero, lowLength] using formula
  have hright : limbValue right < width := limbValue_lt_pow right hr
  have hout : limbValue output < width := by
    have bound := limbValue_lt_pow output valid
    rw [outputLength] at bound
    exact bound
  have hsub : limbValue left - limbValue right < width := by omega
  have addBack : limbValue output + width * limbValue high =
      (limbValue left - limbValue right) + width * borrow := by omega
  have modEq := congrArg (fun x => x % width) addBack
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hout, Nat.mod_eq_of_lt hsub] at modEq
  exact modEq

end HermiteSVP.RiscvCandidate.ProgramDivBody.Inplace
