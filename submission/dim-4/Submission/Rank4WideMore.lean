import Submission.Rank4WideArithmetic

namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Two-word negation with the borrow from the low word. -/
theorem wide_neg (hi lo : Word) (hpos : 0 < wideNat hi lo) :
    wideNat (0#64 - hi - (if (0#64).ult lo then 1#64 else 0#64)) (0#64 - lo)
      = 2^128 - wideNat hi lo := by
  have hh := hi.isLt
  have hl := lo.isLt
  unfold wideNat at *
  rw [BitVec.ult_eq_decide]
  simp only [BitVec.toNat_zero]
  by_cases h : 0 < lo.toNat
  · simp only [h, decide_true, ite_true]
    simp only [ite_true, BitVec.toNat_sub, BitVec.toNat_zero, Nat.add_zero, BitVec.toNat_ofNat]
    omega
  · have hl0 : lo.toNat = 0 := by omega
    rw [hl0] at *
    simp only [Nat.lt_irrefl, decide_false, Bool.false_eq_true, ite_false, BitVec.toNat_sub,
      BitVec.toNat_zero, Nat.add_zero]
    omega

/-- A small two-word natural has zero high limb and the low limb equals it. -/
theorem wide_low {hi lo : Word} (h : wideNat hi lo < 2^62) :
    hi = 0#64 ∧ lo.toNat = wideNat hi lo := by
  have hh : hi.toNat = 0 := by unfold wideNat at h; omega
  refine ⟨BitVec.eq_of_toNat_eq (by simpa using hh), ?_⟩
  simp [wideNat,hh]

/-- At the final division site, the machine's unsigned quotient is the
    tie-toward-zero nearest integer. This includes proving no wrap in the bias. -/
theorem divide_word_exact (nl dl : Word)
    (hn : nl.toNat < 2^62) (hd : dl.toNat < 2^62) (hd0 : 0 < dl.toNat) :
    (rv64_divu (nl + ((dl + signExtend12 (-1 : BitVec 12)) >>> 1)) dl).toNat
      = (nl.toNat + (dl.toNat-1)/2) / dl.toNat := by
  have hne : dl ≠ 0#64 := by intro h; rw [h] at hd0; simp at hd0
  have hsign : (signExtend12 (-1 : BitVec 12)).toNat = 2^64-1 := by decide
  unfold rv64_divu
  rw [if_neg (by simpa using hne)]
  rw [BitVec.toNat_udiv, BitVec.toNat_add, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_add, hsign]
  have hm : (dl.toNat + (2^64-1)) % 2^64 = dl.toNat-1 := by omega
  rw [hm, Nat.mod_eq_of_lt (by omega)]

end HermiteSVP.Rank4Research
