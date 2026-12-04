import Mathlib.Tactic

/-! Finite, ordered function updates for register and memory frame proofs. -/

namespace HermiteSVP.RiscvCandidate

def prefixWrites {α β : Type} [DecidableEq α]
    (keys : Nat → α) (values : Nat → β) (initial : α → β) (count : Nat) : α → β :=
  (List.range count).foldl (fun current i => Function.update current (keys i) (values i)) initial

theorem prefixWrites_zero {α β : Type} [DecidableEq α]
    (keys : Nat → α) (values : Nat → β) (initial : α → β) :
    prefixWrites keys values initial 0 = initial := rfl

theorem prefixWrites_succ {α β : Type} [DecidableEq α]
    (keys : Nat → α) (values : Nat → β) (initial : α → β) (count : Nat) :
    prefixWrites keys values initial (count + 1) =
      Function.update (prefixWrites keys values initial count) (keys count) (values count) := by
  simp only [prefixWrites, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem prefixWrites_succ_beq {α β : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (keys : Nat → α) (values : Nat → β) (initial : α → β) (count : Nat) :
    (fun key => if key == keys count then values count
      else prefixWrites keys values initial count key) =
        prefixWrites keys values initial (count + 1) := by
  rw [prefixWrites_succ]
  funext key
  simp [Function.update]

theorem prefixWrites_outside {α β : Type} [DecidableEq α]
    (keys : Nat → α) (values : Nat → β) (initial : α → β) (count : Nat) (key : α)
    (outside : ∀ i < count, key ≠ keys i) :
    prefixWrites keys values initial count key = initial key := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [prefixWrites_succ, Function.update_of_ne (outside count (by omega))]
      exact ih (fun i hi => outside i (by omega))

theorem prefixWrites_inside {α β : Type} [DecidableEq α]
    (keys : Nat → α) (values : Nat → β) (initial : α → β) (count i : Nat)
    (inside : i < count)
    (distinct : ∀ j < count, ∀ k < count, keys j = keys k → j = k) :
    prefixWrites keys values initial count (keys i) = values i := by
  induction count with
  | zero => omega
  | succ count ih =>
      rw [prefixWrites_succ]
      by_cases last : i = count
      · subst i
        simp
      · rw [Function.update_of_ne (fun equal =>
          last (distinct i inside count (by omega) equal))]
        exact ih (by omega) (fun j hj k hk => distinct j (by omega) k (by omega))

end HermiteSVP.RiscvCandidate
