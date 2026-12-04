import RiscvCandidate.LimbShift

/-! Canonical variable-length output of the one-bit integer shift. -/

namespace HermiteSVP.RiscvCandidate

def shiftedDigits (digits : List Nat) (carry : Nat) : List Nat :=
  let result := shiftLimbs digits carry
  result.1 ++ if result.2 = 0 then [] else [result.2]

theorem shiftedDigits_cons (digit : Nat) (rest : List Nat) (carry : Nat) :
    shiftedDigits (digit :: rest) carry =
      (2 * digit + carry) % limbBase ::
        shiftedDigits rest ((2 * digit + carry) / limbBase) := rfl

theorem shiftedDigits_nonempty (digits : List Nat) (carry : Nat)
    (nonempty : digits ≠ []) : shiftedDigits digits carry ≠ [] := by
  cases digits with
  | nil => exact absurd rfl nonempty
  | cons digit rest => rw [shiftedDigits_cons]; exact List.cons_ne_nil _ _

theorem shiftedDigits_valid (digits : List Nat) (carry : Nat)
    (valid : ValidLimbs digits) (bit : carry < 2) :
    ValidLimbs (shiftedDigits digits carry) := by
  obtain ⟨output, _, finalBit, _⟩ := shiftLimbs_correct digits carry valid bit
  intro digit member
  simp only [shiftedDigits, List.mem_append] at member
  rcases member with member | member
  · exact output digit member
  · split at member
    · simp at member
    · simp only [List.mem_singleton] at member
      subst digit
      exact finalBit.trans_le (by decide)

theorem shiftedDigits_length (digits : List Nat) (carry : Nat)
    (valid : ValidLimbs digits) (bit : carry < 2) :
    (shiftedDigits digits carry).length =
      digits.length + if (shiftLimbs digits carry).2 = 0 then 0 else 1 := by
  obtain ⟨_, length, _, _⟩ := shiftLimbs_correct digits carry valid bit
  simp only [shiftedDigits, List.length_append, length]
  split <;> rfl

theorem limbValue_append (first second : List Nat) :
    limbValue (first ++ second) =
      limbValue first + limbBase ^ first.length * limbValue second := by
  induction first with
  | nil => simp [limbValue]
  | cons digit rest ih =>
      simp only [List.cons_append, limbValue, List.length_cons, ih]
      rw [pow_succ]
      ring

theorem shiftedDigits_value (digits : List Nat) (carry : Nat)
    (valid : ValidLimbs digits) (bit : carry < 2) :
    limbValue (shiftedDigits digits carry) = 2 * limbValue digits + carry := by
  obtain ⟨_, length, _, value⟩ := shiftLimbs_correct digits carry valid bit
  unfold shiftedDigits
  rw [limbValue_append, length]
  split <;> rename_i final
  · simpa [limbValue, final] using value
  · simpa [limbValue] using value

theorem shiftedDigits_canonical (digits : List Nat) (carry : Nat)
    (valid : ValidLimbs digits) (bit : carry < 2)
    (canonical : digits ≠ [] → digits.getLast! ≠ 0) :
    shiftedDigits digits carry ≠ [] → (shiftedDigits digits carry).getLast! ≠ 0 := by
  induction digits generalizing carry with
  | nil =>
      simp only [shiftedDigits, shiftLimbs, List.nil_append]
      by_cases zero : carry = 0 <;> simp [zero]
  | cons digit rest ih =>
      have digitBound := valid digit (by simp)
      have restValid : ValidLimbs rest := fun d member => valid d (by simp [member])
      have nextBit : (2 * digit + carry) / limbBase < 2 := by
        apply (Nat.div_lt_iff_lt_mul (show 0 < limbBase by decide)).mpr
        omega
      rw [shiftedDigits_cons]
      intro _
      by_cases empty : rest = []
      · subst rest
        have digitNonzero : digit ≠ 0 := by simpa using canonical (by simp)
        simp only [shiftedDigits, shiftLimbs, List.nil_append]
        by_cases noCarry : (2 * digit + carry) / limbBase = 0
        · simp only [noCarry, ↓reduceIte]
          have totalBound : 2 * digit + carry < limbBase :=
            (Nat.div_eq_zero_iff.mp noCarry).resolve_left (by decide)
          simp only [List.getLast!_eq_getLast?_getD, List.getLast?_singleton,
            Option.getD_some, Nat.mod_eq_of_lt totalBound]
          omega
        · simp [noCarry]
      · have restCanonical : rest ≠ [] → rest.getLast! ≠ 0 := by
          intro _
          have initial := canonical (List.cons_ne_nil digit rest)
          cases rest with
          | nil => exact absurd rfl empty
          | cons next tail => simpa using initial
        have tailNonempty := shiftedDigits_nonempty rest
          ((2 * digit + carry) / limbBase) empty
        have tailCanonical := ih _ restValid nextBit restCanonical tailNonempty
        generalize shiftedDigits rest ((2 * digit + carry) / limbBase) = tail at *
        cases tail with
        | nil => exact absurd rfl tailNonempty
        | cons last tail => simpa using tailCanonical

end HermiteSVP.RiscvCandidate
