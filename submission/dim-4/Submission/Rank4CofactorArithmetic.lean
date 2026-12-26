import Submission.Rank4ScaledError

/-! Exact modular arithmetic of the two-word Gram/cofactor code. -/
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def wideWord (hi lo : Word) : BitVec 128 := BitVec.ofNat 128 (wideNat hi lo)

theorem wideWord_toNat (hi lo : Word) :
    (wideWord hi lo).toNat = wideNat hi lo := by
  unfold wideWord
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wideNat_lt hi lo)]

theorem wide_split (x : BitVec 128) :
    wideWord ((x >>> (64 : Nat)).truncate 64) (x.truncate 64) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [wideWord_toNat]
  unfold wideNat
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  have hh : x.toNat / 2^64 < 2^64 := by omega
  rw [Nat.mod_eq_of_lt hh]
  omega

/-- Borrow is computed from the low limbs before subtraction. -/
theorem wide_sub (ah al bh bl : Word) :
    wideWord (ah-bh-(if al.ult bl then 1#64 else 0#64)) (al-bl) =
      wideWord ah al - wideWord bh bl := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, wideWord_toNat, wideWord_toNat, wideWord_toNat]
  unfold wideNat
  have ha := ah.isLt
  have hb := bh.isLt
  have hc := al.isLt
  have hd := bl.isLt
  rw [BitVec.ult_eq_decide]
  by_cases h : al.toNat < bl.toNat
  · simp only [h, decide_true, ite_true, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, BitVec.toNat_sub, BitVec.toNat_zero]
    omega

/-- Carry is detected by comparing the wrapped low sum against its addend. -/
theorem wide_add (ah al bh bl : Word) :
    wideWord (ah+bh+(if (al+bl).ult bl then 1#64 else 0#64)) (al+bl) =
      wideWord ah al + wideWord bh bl := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, wideWord_toNat, wideWord_toNat, wideWord_toNat]
  unfold wideNat
  have ha := ah.isLt
  have hb := bh.isLt
  have hc := al.isLt
  have hd := bl.isLt
  rw [BitVec.ult_eq_decide, BitVec.toNat_add]
  by_cases h : (al.toNat+bl.toNat)%2^64 < bl.toNat
  · simp only [h, decide_true, ite_true, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, BitVec.toNat_add, BitVec.toNat_zero]
    omega

theorem wide_zero : wideWord 0#64 0#64 = 0#128 := by decide

theorem wide_high_add (h l z : Word) :
    wideWord (h+z) l = wideWord h l + wideWord z 0#64 := by
  have hh := wide_add h l z 0#64
  simpa [BitVec.ult_eq_decide] using hh

theorem low_signExtend (x : Word) : (x.signExtend 128).setWidth 64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_signExtend]
  rw [BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128)]
  have hx := x.isLt
  split <;> omega

theorem low_zeroExtend (x : Word) : (x.setWidth 128).setWidth 64 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128)]
  exact Nat.mod_eq_of_lt x.isLt

theorem wide_mul_signed (a b : Word) :
    wideWord (rv64_mulh a b) (a*b) = a.signExtend 128 * b.signExtend 128 := by
  let x := a.signExtend 128 * b.signExtend 128
  have hl : x.truncate 64 = a*b := by
    unfold x
    change (a.signExtend 128 * b.signExtend 128).setWidth 64 = _
    rw [BitVec.setWidth_mul _ _ (by decide : 64 ≤ 128), low_signExtend, low_signExtend]
  unfold rv64_mulh
  rw [← hl]
  exact wide_split x

theorem wide_mul_mixed (lo x : Word) :
    wideWord (rv64_mulhsu x lo) (lo*x) = lo.zeroExtend 128 * x.signExtend 128 := by
  let p := x.signExtend 128 * lo.zeroExtend 128
  have hl : p.truncate 64 = lo*x := by
    unfold p
    change (x.signExtend 128 * lo.setWidth 128).setWidth 64 = _
    rw [BitVec.setWidth_mul _ _ (by decide : 64 ≤ 128), low_signExtend, low_zeroExtend, BitVec.mul_comm]
  unfold rv64_mulhsu
  rw [← hl, wide_split p, BitVec.mul_comm]

theorem wide_as_sum (hi lo : Word) :
    wideWord hi lo = (hi.zeroExtend 128 <<< (64 : Nat)) + lo.zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  rw [wideWord_toNat]
  unfold wideNat
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128)]
  have hh := hi.isLt
  have hl := lo.isLt
  omega

theorem wide_high_mul (h x : Word) :
    wideWord (h*x) 0#64 = wideWord h 0#64 * x.signExtend 128 := by
  let p := h.zeroExtend 128 * x.signExtend 128
  have hl : p.truncate 64 = h*x := by
    unfold p
    change (h.setWidth 128 * x.signExtend 128).setWidth 64 = _
    rw [BitVec.setWidth_mul _ _ (by decide : 64 ≤ 128), low_zeroExtend, low_signExtend]
  rw [wide_as_sum, wide_as_sum]
  simp only [show (0#64).zeroExtend 128 = 0#128 by decide, BitVec.add_zero]
  rw [← hl]
  have he : ((p.truncate 64).zeroExtend 128 <<< (64 : Nat)) = p <<< (64 : Nat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128), BitVec.toNat_setWidth]
    omega
  rw [he]
  unfold p
  simp only [BitVec.shiftLeft_eq_mul_twoPow]
  rw [BitVec.mul_assoc, BitVec.mul_comm (x.signExtend 128), ← BitVec.mul_assoc]

/-- The three multiplication instructions produce the full low 128 bits of a
    signed two-word by signed one-word product, including negative cofactors. -/
theorem wide_mul_word (hi lo x : Word) :
    wideWord (rv64_mulhsu x lo + hi*x) (lo*x) = wideWord hi lo * x.signExtend 128 := by
  rw [wide_high_add, wide_mul_mixed, wide_high_mul]
  have he : wideWord hi lo = lo.zeroExtend 128 + wideWord hi 0#64 := by
    rw [wide_as_sum,wide_as_sum]
    simp [BitVec.add_comm]
  rw [he, BitVec.add_mul]

end HermiteSVP.Rank4Research
