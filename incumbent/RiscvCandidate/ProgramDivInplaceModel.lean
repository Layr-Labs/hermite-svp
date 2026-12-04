import RiscvCandidate.LimbAddSub
import RiscvCandidate.ShiftCanonical

namespace HermiteSVP.RiscvCandidate.ProgramDivBody.Inplace

/-- A known-small nonnegative difference is determined by subtracting the
low limbs modulo the corresponding power of the limb radix. -/
theorem low_subtraction_at (left right : List Nat) (cut : Nat)
    (leftRoom : cut ≤ left.length) (rightRoom : cut ≤ right.length)
    (hl : ValidLimbs left) (hr : ValidLimbs right)
    (ordered : limbValue right ≤ limbValue left)
    (small : limbValue left - limbValue right < limbBase^cut) :
    let output := (subLimbs (left.take cut) (right.take cut) 0).1
    ValidLimbs output ∧ output.length = cut ∧
      limbValue output = limbValue left - limbValue right := by
  let lhs := left.take cut
  let rhs := right.take cut
  let width := limbBase ^ cut
  let borrow := (subLimbs lhs rhs 0).2
  let output := (subLimbs lhs rhs 0).1
  have leftLength : lhs.length = cut := by simp [lhs,Nat.min_eq_left leftRoom]
  have rightLength : rhs.length = cut := by simp [rhs,Nat.min_eq_left rightRoom]
  have leftValid : ValidLimbs lhs := fun d m => hl d (List.mem_of_mem_take m)
  have rightValid : ValidLimbs rhs := fun d m => hr d (List.mem_of_mem_take m)
  obtain ⟨valid,length,_,formula⟩ := subLimbs_correct lhs rhs 0
    (leftLength.trans rightLength.symm) leftValid rightValid (by decide)
  change ValidLimbs output ∧ output.length = cut ∧ _
  have outLen : output.length = cut := length.trans leftLength
  refine ⟨valid,outLen,?_⟩
  have splitLeft : limbValue left = limbValue lhs + width * limbValue (left.drop cut) := by
    have expanded := limbValue_append lhs (left.drop cut)
    have both : lhs ++ left.drop cut = left := List.take_append_drop _ _
    rw [both,leftLength] at expanded
    exact expanded
  have splitRight : limbValue right = limbValue rhs + width * limbValue (right.drop cut) := by
    have expanded := limbValue_append rhs (right.drop cut)
    have both : rhs ++ right.drop cut = right := List.take_append_drop _ _
    rw [both,rightLength] at expanded
    exact expanded
  have eq : limbValue output + limbValue rhs = limbValue lhs + width * borrow := by
    simpa only [Nat.add_zero,leftLength] using formula
  have outputFits : limbValue output < width := by
    have bound := limbValue_lt_pow output valid
    rw [outLen] at bound
    exact bound
  have addBack : limbValue output + width * limbValue (left.drop cut) =
      (limbValue left - limbValue right) + width * (borrow + limbValue (right.drop cut)) := by
    rw [Nat.mul_add]
    omega
  have modulo := congrArg (fun x => x % width) addBack
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt outputFits,
    Nat.mod_eq_of_lt (show limbValue left-limbValue right < width from small)] at modulo
  exact modulo

theorem difference_below_cut (first second : List Nat) (cut : Nat)
    (firstValid : ValidLimbs first)
    (firstRoom : cut ≤ first.length) (secondRoom : cut ≤ second.length)
    (sameHigh : first.drop cut = second.drop cut) :
    limbValue first - limbValue second < limbBase^cut := by
  have expandFirst := limbValue_append (first.take cut) (first.drop cut)
  have expandSecond := limbValue_append (second.take cut) (second.drop cut)
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left firstRoom] at expandFirst
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left secondRoom,←sameHigh] at expandSecond
  rw [expandFirst,expandSecond,Nat.add_sub_add_right]
  have prefixValid : ValidLimbs (first.take cut) := fun d member => firstValid d (List.mem_of_mem_take member)
  have prefixWidth := limbValue_lt_pow (first.take cut) prefixValid
  rw [List.length_take,Nat.min_eq_left firstRoom] at prefixWidth
  exact (Nat.sub_le _ _).trans_lt prefixWidth

end HermiteSVP.RiscvCandidate.ProgramDivBody.Inplace
