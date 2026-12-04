import RiscvCandidate.ProgramAddSubDigit
import RiscvCandidate.ShiftCanonical
import Mathlib.Data.List.TakeDrop

namespace HermiteSVP.RiscvCandidate.ProgramAddSub

set_option maxRecDepth 20000
set_option maxHeartbeats 400000

def magnitudePrefix (addition : Bool) (left right : List Nat) (carry : Nat) :
    Nat → List Nat × Nat :=
  Nat.rec ([], carry) fun index previous =>
    let current := digitResult addition (left[index]?.getD 0) (right[index]?.getD 0) previous.2
    (previous.1 ++ [current.1], current.2)

theorem magnitudePrefix_zero (addition : Bool) (left right : List Nat) (carry : Nat) :
    magnitudePrefix addition left right carry 0 = ([], carry) := rfl

theorem magnitudePrefix_succ (addition : Bool) (left right : List Nat)
    (carry index : Nat) :
    magnitudePrefix addition left right carry (index + 1) =
      let previous := magnitudePrefix addition left right carry index
      let current := digitResult addition (left[index]?.getD 0) (right[index]?.getD 0) previous.2
      (previous.1 ++ [current.1], current.2) := rfl

theorem magnitudePrefix_length (addition : Bool) (left right : List Nat) (carry index : Nat) :
    (magnitudePrefix addition left right carry index).1.length = index := by
  induction index with
  | zero => rfl
  | succ index ih => simp only [magnitudePrefix_succ, List.length_append,
      List.length_singleton, ih]

theorem valid_getD (digits : List Nat) (valid : ValidLimbs digits) (index : Nat) :
    digits[index]?.getD 0 < limbBase := by
  by_cases inside : index < digits.length
  · simpa [List.getElem?_eq_getElem inside] using
      valid digits[index] (List.getElem_mem inside)
  · simp [List.getElem?_eq_none (by omega : digits.length ≤ index)]
    decide

theorem magnitudePrefix_bounds (addition : Bool) (left right : List Nat) (carry index : Nat)
    (leftValid : ValidLimbs left) (rightValid : ValidLimbs right) (bit : carry < 2) :
    ValidLimbs (magnitudePrefix addition left right carry index).1 ∧
      (magnitudePrefix addition left right carry index).2 < 2 := by
  induction index with
  | zero => exact ⟨by simp [magnitudePrefix_zero, ValidLimbs], bit⟩
  | succ index ih =>
    have current := digitResult_bounds addition (left[index]?.getD 0) (right[index]?.getD 0)
      (magnitudePrefix addition left right carry index).2
      (valid_getD left leftValid index) (valid_getD right rightValid index) ih.2
    rw [magnitudePrefix_succ]
    refine ⟨?_, current.2⟩
    intro digit member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with member | rfl
    · exact ih.1 digit member
    · exact current.1

theorem limbValue_take_succ (digits : List Nat) (index : Nat) :
    limbValue (digits.take (index + 1)) =
      limbValue (digits.take index) + limbBase ^ index * digits[index]?.getD 0 := by
  by_cases inside : index < digits.length
  · rw [← List.take_concat_get' digits index inside, limbValue_append]
    simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt inside),
      List.getElem?_eq_getElem inside, limbValue]
  · have before : digits.take index = digits := List.take_of_length_le (by omega)
    have after : digits.take (index + 1) = digits := List.take_of_length_le (by omega)
    simp [before, after, List.getElem?_eq_none (by omega : digits.length ≤ index)]

theorem magnitudePrefix_add_value (left right : List Nat) (carry index : Nat)
    (leftValid : ValidLimbs left) (rightValid : ValidLimbs right) (bit : carry < 2) :
    limbValue (magnitudePrefix true left right carry index).1 +
        limbBase ^ index * (magnitudePrefix true left right carry index).2 =
      limbValue (left.take index) + limbValue (right.take index) + carry := by
  induction index with
  | zero => simp [magnitudePrefix_zero, limbValue]
  | succ index ih =>
    have split := (addLimb_correct (left[index]?.getD 0) (right[index]?.getD 0)
      (magnitudePrefix true left right carry index).2
      (valid_getD left leftValid index) (valid_getD right rightValid index)
      (magnitudePrefix_bounds true left right carry index leftValid rightValid bit).2).2.2
    simp only [magnitudePrefix_succ, limbValue_append, magnitudePrefix_length,
      limbValue, Nat.mul_zero, Nat.add_zero, digitResult, if_true]
    rw [limbValue_take_succ, limbValue_take_succ, pow_succ]
    nlinarith [congrArg (fun x => limbBase ^ index * x) split]

theorem magnitudePrefix_sub_value (left right : List Nat) (borrow index : Nat)
    (leftValid : ValidLimbs left) (rightValid : ValidLimbs right) (bit : borrow < 2) :
    limbValue (magnitudePrefix false left right borrow index).1 +
        limbValue (right.take index) + borrow =
      limbValue (left.take index) +
        limbBase ^ index * (magnitudePrefix false left right borrow index).2 := by
  induction index with
  | zero => simp [magnitudePrefix_zero, limbValue]
  | succ index ih =>
    have split := (subLimb_correct (left[index]?.getD 0) (right[index]?.getD 0)
      (magnitudePrefix false left right borrow index).2
      (valid_getD left leftValid index) (valid_getD right rightValid index)
      (magnitudePrefix_bounds false left right borrow index leftValid rightValid bit).2).2.2
    simp only [magnitudePrefix_succ, limbValue_append, magnitudePrefix_length,
      limbValue, Nat.mul_zero, Nat.add_zero, digitResult, Bool.false_eq_true, if_false]
    rw [limbValue_take_succ, limbValue_take_succ, pow_succ]
    nlinarith [congrArg (fun x => limbBase ^ index * x) split]

theorem magnitudePrefix_sub_borrow_zero (left right : List Nat) (borrow count : Nat)
    (leftValid : ValidLimbs left) (rightValid : ValidLimbs right) (bit : borrow < 2)
    (leftLength : left.length ≤ count) (rightLength : right.length ≤ count)
    (ordered : limbValue right + borrow ≤ limbValue left) :
    (magnitudePrefix false left right borrow count).2 = 0 ∧
      limbValue (magnitudePrefix false left right borrow count).1 =
        limbValue left - limbValue right - borrow := by
  have bounds := magnitudePrefix_bounds false left right borrow count leftValid rightValid bit
  have value := magnitudePrefix_sub_value left right borrow count leftValid rightValid bit
  rw [List.take_of_length_le leftLength, List.take_of_length_le rightLength] at value
  have outputBound := limbValue_lt_pow _ bounds.1
  rw [magnitudePrefix_length] at outputBound
  have zero : (magnitudePrefix false left right borrow count).2 = 0 := by
    by_contra nonzero
    have one : (magnitudePrefix false left right borrow count).2 = 1 := by omega
    rw [one] at value
    omega
  refine ⟨zero, ?_⟩
  rw [zero] at value
  omega

attribute [irreducible] magnitudePrefix

end HermiteSVP.RiscvCandidate.ProgramAddSub
