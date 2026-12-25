import Submission.NormalizedEstimate
import Submission.Digit32Pair
import Submission.Digit32Normalization

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.NormalizedEstimate
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32

theorem divu_value (a b : Word) (positive : 0<b.toNat) :
    (rv64_divu a b).toNat=a.toNat/b.toNat := by
  have nonzero : b≠0#64 := by intro zero;subst b;contradiction
  simp [rv64_divu,nonzero,BitVec.toNat_udiv]

theorem cap_nat (s : State) :
    ((capState s).getReg .x10).toNat =
      min (s.getReg .x10).toNat (s.getReg .x25).toNat := by
  rw [cap_word]
  unfold capWord
  split
  · rename_i smaller
    have h := BitVec.ult_iff_toNat_lt.mp smaller
    exact (min_eq_right (Nat.le_of_lt h)).symm
  · rename_i larger
    have h : (s.getReg .x10).toNat≤(s.getReg .x25).toNat := by
      by_contra less
      exact larger (BitVec.ult_iff_toNat_lt.mpr (by omega))
    exact (min_eq_left h).symm

def estimatedState (s : State) : State := remainderState (capState (prepareState s))

theorem estimate_value (s : State)
    (high : Digit (s.getMem (pairAddress s)))
    (lowDigit : Digit (s.getMem (pairAddress s+signExtend12 (-8 : BitVec 12))))
    (positive : 0<(s.getReg .x27).toNat)
    (mask : (s.getReg .x25).toNat=base-1) :
    ((estimatedState s).getReg .x10).toNat =
      min (((s.getMem (pairAddress s)).toNat*base+
        (s.getMem (pairAddress s+signExtend12 (-8 : BitVec 12))).toNat)/
        (s.getReg .x27).toNat) (base-1) := by
  have reg10 := remainder_reserved (capState (prepareState s)) .x10 (by decide)
  change ((remainderState (capState (prepareState s))).getReg .x10).toNat=_
  rw [reg10,cap_nat,prepare_quotient,
    prepare_reserved s .x25 (by decide),mask,divu_value _ _ positive]
  exact congrArg (fun pair => min (pair/(s.getReg .x27).toNat) (base-1))
    (digit_pair_value _ _ high lowDigit)

theorem remainder_nat (s : State)
    (digitQ : Digit (s.getReg .x10)) (digitTop : Digit (s.getReg .x27))
    (fits : (s.getReg .x10).toNat*(s.getReg .x27).toNat≤(s.getReg .x4).toNat) :
    ((remainderState s).getReg .x26).toNat=
      (s.getReg .x4).toNat-(s.getReg .x10).toNat*(s.getReg .x27).toNat := by
  rw [remainder_value]
  have product := digit_product_value _ _ digitQ digitTop
  have order : s.getReg .x10*s.getReg .x27≤s.getReg .x4 := by
    rw [BitVec.le_def,product]
    exact fits
  rw [BitVec.toNat_sub_of_le order,product]

end HermiteSVP.Lll.NormalizedEstimate

#print axioms HermiteSVP.Lll.NormalizedEstimate.divu_value
#print axioms HermiteSVP.Lll.NormalizedEstimate.cap_nat
#print axioms HermiteSVP.Lll.NormalizedEstimate.estimate_value
#print axioms HermiteSVP.Lll.NormalizedEstimate.remainder_nat
