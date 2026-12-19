import Submission.Digit32

set_option autoImplicit false
namespace HermiteSVP.Lll.Digit32
open RiscvZkvm.Rv64

theorem digit_upper_bit_false (x : Word) (digit : Digit x) (i : Nat)
    (high : 32 ≤ i) : x.getLsbD i=false := by
  by_cases inside : i < 64
  · by_cases bit : x.getLsbD i=true
    · have lowBound : 2^i ≤ x.toNat :=
        BitVec.two_pow_le_toNat_of_getElem_eq_true inside bit
      have power : 2^32 ≤ 2^i := Nat.pow_le_pow_right (by decide) high
      change x.toNat < 2^32 at digit
      omega
    · cases e : x.getLsbD i <;> simp_all
  · rw [BitVec.getLsbD_eq_getMsbD]
    simp [inside]

theorem digit_pair_disjoint (hi lo : Word) (lowDigit : Digit lo) :
    (hi <<< 32) &&& lo=0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  by_cases low : i < 32
  · simp [BitVec.getLsbD_shiftLeft,low]
  · simp [digit_upper_bit_false lo lowDigit i (by omega)]

theorem digit_pair_value (hi lo : Word) (highDigit : Digit hi) (lowDigit : Digit lo) :
    ((hi <<< 32) ||| lo).toNat=hi.toNat*base+lo.toNat := by
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ (digit_pair_disjoint hi lo lowDigit)]
  have fits : hi.toNat*base+lo.toNat < 2^64 := by
    change hi.toNat<2^32 at highDigit
    change lo.toNat<2^32 at lowDigit
    norm_num [base] at *
    omega
  have highFits : hi.toNat*base < 2^64 := by omega
  rw [BitVec.toNat_add,BitVec.toNat_shiftLeft]
  simp only [Nat.shiftLeft_eq,show 2^32=base by rfl,
    Nat.mod_eq_of_lt highFits,Nat.mod_eq_of_lt fits]

theorem digit_product_value (x y : Word) (hx : Digit x) (hy : Digit y) :
    (x*y).toNat=x.toNat*y.toNat := by
  rw [BitVec.toNat_mul]
  apply Nat.mod_eq_of_lt
  have small := Nat.mul_lt_mul_of_lt_of_lt hx hy
  simpa [base,Digit] using small

end HermiteSVP.Lll.Digit32
