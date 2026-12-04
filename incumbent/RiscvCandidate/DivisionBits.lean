import RiscvCandidate.LimbArithmetic
import RiscvCandidate.RestoringDivision

/-! Relating the division loop's limb/bit addressing to the dividend integer. -/

namespace HermiteSVP.RiscvCandidate

theorem limbValue_div_base (digit : Nat) (rest : List Nat) (bounded : digit < limbBase) :
    limbValue (digit :: rest) / limbBase = limbValue rest := by
  rw [limbValue, Nat.add_mul_div_left _ _ (by decide : 0 < limbBase)]
  simp [Nat.div_eq_of_lt bounded]

theorem limbValue_get_digit (digits : List Nat) (valid : ValidLimbs digits)
    (i : Nat) (inside : i < digits.length) :
    limbValue digits / limbBase ^ i % limbBase = digits[i] := by
  induction digits generalizing i with
  | nil => simp at inside
  | cons digit rest ih =>
      have digitBound := valid digit (by simp)
      have restValid : ValidLimbs rest := fun d h => valid d (by simp [h])
      cases i with
      | zero => simp [limbValue, Nat.mod_eq_of_lt digitBound]
      | succ i =>
          have bound : i < rest.length := by simpa using inside
          rw [pow_succ, Nat.mul_comm (limbBase ^ i) limbBase, ← Nat.div_div_eq_div_mul,
            limbValue_div_base digit rest digitBound]
          exact ih restValid i bound

theorem limbValue_testBit (digits : List Nat) (valid : ValidLimbs digits)
    (bit : Nat) (inside : bit < 32 * digits.length) :
    Nat.testBit (limbValue digits) bit =
      Nat.testBit (digits[bit / 32]'(by omega)) (bit % 32) := by
  have digit := limbValue_get_digit digits valid (bit / 32) (by omega)
  have power : limbBase ^ (bit / 32) = 2 ^ (32 * (bit / 32)) := by
    simp [limbBase, pow_mul]
  rw [power] at digit
  have equality := congrArg (fun value => Nat.testBit value (bit % 32)) digit
  change Nat.testBit (limbValue digits / 2 ^ (32 * (bit / 32)) % 2 ^ 32) (bit % 32) = _
    at equality
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    decide_eq_true (by omega : bit % 32 < 32), Bool.true_and] at equality
  simpa only [Nat.mod_add_div bit 32] using equality

namespace RestoringDivision

def scanBits : Nat → Nat → List Bool
  | 0, _ => []
  | width + 1, dividend => Nat.testBit dividend width :: scanBits width dividend

theorem scanBits_length (width dividend : Nat) : (scanBits width dividend).length = width := by
  induction width with
  | zero => rfl
  | succ width ih => simp [scanBits, ih]

theorem scanBits_cons (width dividend : Nat) :
    scanBits (width + 1) dividend = Nat.testBit dividend width :: scanBits width dividend := rfl

theorem scanBits_testBit_shift (width dividend : Nat) :
    scanBits width (dividend / 2) =
      (List.range width).reverse.map (fun bit => Nat.testBit dividend (bit + 1)) := by
  induction width with
  | zero => rfl
  | succ width ih =>
      simp [scanBits, List.range_succ, ih, Nat.testBit_div_two]

theorem scanBits_snoc (width dividend : Nat) :
    scanBits (width + 1) dividend =
      scanBits width (dividend / 2) ++ [Nat.testBit dividend 0] := by
  induction width with
  | zero => rfl
  | succ width ih =>
      simp only [scanBits, Nat.testBit_div_two, List.cons_append]
      congr 1

theorem lowBit_eq_testBit (dividend : Nat) : lowBit dividend = Nat.testBit dividend 0 := by
  simp [lowBit, Nat.testBit_eq_decide_div_mod_eq, Bool.beq_eq_decide_eq]

theorem scanBits_eq_bitsOf (width dividend : Nat) :
    scanBits width dividend = bitsOf width dividend := by
  induction width generalizing dividend with
  | zero => rfl
  | succ width ih =>
      rw [scanBits_snoc, ih, bitsOf, lowBit_eq_testBit]

theorem scanBits_value (width dividend : Nat) (fits : dividend < 2 ^ width) :
    value (scanBits width dividend) = dividend := by
  rw [scanBits_eq_bitsOf, bitsOf_value width dividend fits]

theorem divide_limb_scan (digits : List Nat) (valid : ValidLimbs digits)
    (divisor : Nat) (positive : 0 < divisor) :
    divide divisor (scanBits (32 * digits.length) (limbValue digits)) =
      (limbValue digits / divisor, limbValue digits % divisor) := by
  rw [scanBits_eq_bitsOf]
  apply divide_nat_correct _ _ _ _ positive
  have bound := limbValue_lt_pow digits valid
  simpa [limbBase, pow_mul] using bound

end RestoringDivision
end HermiteSVP.RiscvCandidate
