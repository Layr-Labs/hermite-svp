import Submission.Digit32CompareMath

namespace HermiteSVP.Lll.Digit32Capacity
open RiscvZkvm.Rv64 Riscv Digit32 LimbMemory

/-- Canonical zero requires one digit; every other used digit is justified by magnitude. -/
theorem length_le (ws : List Word) (canonical : Digit32Cell.Canonical ws)
    (capacity : Nat) (positive : 0 < capacity) (small : Digit32.value ws < base^capacity) :
    ws.length ≤ capacity := by
  rcases canonical with zero | ⟨nonempty,last⟩
  · subst ws
    simpa only [List.length_singleton] using (show 1 ≤ capacity by omega)
  · have lower := Digit32CompareMath.nonzero_last_lower ws nonempty last
    by_contra larger
    have exponents : capacity ≤ ws.length-1 := by omega
    have monotone := Nat.pow_le_pow_right (show 1 ≤ base by decide) exponents
    omega

theorem signed_natAbs (negative : Bool) (ws : List Word) :
    (Digit32Cell.signedValue negative ws).natAbs = Digit32.value ws := by
  cases negative <;> simp [Digit32Cell.signedValue]

/-- A semantic magnitude bound permits a smaller logical capacity without changing memory. -/
theorem valid_shrink (s : State) (pointer : Word) (physical capacity : Nat)
    (valid : Digit32Cell.Valid s pointer physical) (positive : 0 < capacity)
    (small : (Digit32Cell.value s pointer).natAbs < base^capacity) :
    Digit32Cell.Valid s pointer capacity := by
  refine ⟨valid.positive,?_,valid.digits,valid.canonical,valid.signBit⟩
  have magnitude : Digit32.value (Digit32Cell.words s pointer) < base^capacity := by
    simpa only [Digit32Cell.value,signed_natAbs] using small
  have bound := length_le (Digit32Cell.words s pointer) valid.canonical capacity positive magnitude
  simpa only [Digit32Cell.words,readWords_length] using bound

theorem base_power (capacity : Nat) : base^capacity = 2^(32*capacity) := by
  exact (Nat.pow_mul 2 32 capacity).symm

theorem valid_shrink_bits (s : State) (pointer : Word) (physical capacity bits : Nat)
    (valid : Digit32Cell.Valid s pointer physical) (positive : 0 < capacity)
    (room : bits ≤ 32*capacity) (small : (Digit32Cell.value s pointer).natAbs < 2^bits) :
    Digit32Cell.Valid s pointer capacity := by
  apply valid_shrink s pointer physical capacity valid positive
  rw [base_power]
  exact lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) room)

end HermiteSVP.Lll.Digit32Capacity
