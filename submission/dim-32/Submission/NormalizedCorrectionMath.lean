import Submission.NormalizedCorrection

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.NormalizedCorrection
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32

def lowerDigit (s : State) : Word := s.getMem (s.getReg .x31+signExtend12 (-16 : BitVec 12))

theorem test_nat (s : State) (mask : (s.getReg .x25).toNat=base-1)
    (digitQ : Digit (s.getReg .x10)) (digitV : Digit (s.getReg .x28))
    (digitU : Digit (lowerDigit s)) :
    (needsCorrection s=true) ↔
      ((s.getReg .x26).toNat<base ∧
        (s.getReg .x26).toNat*base+(lowerDigit s).toNat<
          (s.getReg .x10).toNat*(s.getReg .x28).toNat) := by
  by_cases larger : (s.getReg .x25).ult (s.getReg .x26)=true
  · have high := BitVec.ult_iff_toNat_lt.mp larger
    rw [mask] at high
    have notDigit : ¬(s.getReg .x26).toNat<base := by omega
    simp [needsCorrection,larger,notDigit]
  · have digitR : Digit (s.getReg .x26) := by
      have notHigh : ¬(s.getReg .x25).toNat<(s.getReg .x26).toNat :=
        fun h => larger (BitVec.ult_iff_toNat_lt.mpr h)
      rw [mask] at notHigh
      change (s.getReg .x26).toNat<base
      norm_num [base] at notHigh ⊢
      omega
    have rhs : (testRhs s).toNat=(s.getReg .x26).toNat*base+(lowerDigit s).toNat :=
      digit_pair_value _ _ digitR digitU
    have product := digit_product_value _ _ digitQ digitV
    have small : (s.getReg .x26).toNat<base := digitR
    simp [needsCorrection,larger,BitVec.ult_iff_toNat_lt,rhs,product,small]

theorem correction_positive (s : State) (mask : (s.getReg .x25).toNat=base-1)
    (digitQ : Digit (s.getReg .x10)) (digitV : Digit (s.getReg .x28))
    (digitU : Digit (lowerDigit s)) (correct : needsCorrection s=true) :
    0<(s.getReg .x10).toNat := by
  have test := (test_nat s mask digitQ digitV digitU).mp correct
  have productPositive : 0<(s.getReg .x10).toNat*(s.getReg .x28).toNat := by omega
  exact Nat.pos_of_mul_pos_right productPositive

theorem state_q_nat (s : State) (offset : BitVec 13)
    (mask : (s.getReg .x25).toNat=base-1)
    (digitQ : Digit (s.getReg .x10)) (digitV : Digit (s.getReg .x28))
    (digitU : Digit (lowerDigit s)) :
    ((state s offset).getReg .x10).toNat=
      if needsCorrection s then (s.getReg .x10).toNat-1 else (s.getReg .x10).toNat := by
  rw [state_q]
  split
  · rename_i correct
    have positive := correction_positive s mask digitQ digitV digitU correct
    have order : (1 : Word)≤s.getReg .x10 := by rw [BitVec.le_def];exact positive
    rw [BitVec.toNat_sub_of_le order]
    rfl
  · rfl

theorem state_rhat_nat (s : State) (offset : BitVec 13)
    (mask : (s.getReg .x25).toNat=base-1)
    (digitQ : Digit (s.getReg .x10)) (digitV : Digit (s.getReg .x28))
    (digitTop : Digit (s.getReg .x27)) (digitU : Digit (lowerDigit s)) :
    ((state s offset).getReg .x26).toNat=
      if needsCorrection s then (s.getReg .x26).toNat+(s.getReg .x27).toNat
      else (s.getReg .x26).toNat := by
  rw [state_rhat]
  split
  · rename_i correct
    have small := ((test_nat s mask digitQ digitV digitU).mp correct).1
    have topSmall : (s.getReg .x27).toNat<base := digitTop
    have fits : (s.getReg .x26).toNat+(s.getReg .x27).toNat<2^64 := by
      norm_num [base] at small topSmall ⊢
      omega
    rw [BitVec.toNat_add,Nat.mod_eq_of_lt fits]
  · rfl

theorem implements_prefix_correction (s : State) (offset : BitVec 13)
    (u v m q : Nat) (two : 2≤m)
    (mask : (s.getReg .x25).toNat=base-1)
    (quotient : (s.getReg .x10).toNat=q) (digitQ : Digit (s.getReg .x10))
    (nextV : (s.getReg .x28).toNat=(v/base^(m-2))%base)
    (nextU : (lowerDigit s).toNat=(u/base^(m-2))%base)
    (rhat : (s.getReg .x26).toNat=u/base^(m-1)-q*(v/base^(m-1)))
    (fits : q*(v/base^(m-1))≤u/base^(m-1)) :
    ((state s offset).getReg .x10).toNat=
      KnuthDivision.correct (u/base^(m-2)) (v/base^(m-2)) q := by
  have digitV : Digit (s.getReg .x28) := by
    change (s.getReg .x28).toNat<base
    rw [nextV]
    exact Nat.mod_lt _ (by decide)
  have digitU : Digit (lowerDigit s) := by
    change (lowerDigit s).toNat<base
    rw [nextU]
    exact Nat.mod_lt _ (by decide)
  have test := test_nat s mask digitQ digitV digitU
  rw [quotient,nextV,nextU,rhat] at test
  have comparison := prefix_correction_test u v m q two
    (by rw [← quotient];exact digitQ) fits
  have test' : (needsCorrection s=true) ↔ u/base^(m-2)<q*(v/base^(m-2)) := by
    rw [Nat.mul_comm (u/base^(m-1)-q*(v/base^(m-1))) base] at test
    exact test.trans comparison
  rw [state_q_nat s offset mask digitQ digitV digitU,quotient]
  unfold KnuthDivision.correct
  exact if_congr test' rfl rfl

end HermiteSVP.Lll.NormalizedCorrection

#print axioms HermiteSVP.Lll.NormalizedCorrection.test_nat
#print axioms HermiteSVP.Lll.NormalizedCorrection.state_q_nat
#print axioms HermiteSVP.Lll.NormalizedCorrection.state_rhat_nat
#print axioms HermiteSVP.Lll.NormalizedCorrection.implements_prefix_correction
