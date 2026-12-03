import RiscvCandidate.MulFast

/-!
Small word facts shared by the `mul64` fast paths (`MulFast2` .. `MulFast4`): sign-extended
offsets, length masks, the `sltu` carry bit and its value.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem fmask4_eq (L : Nat) (hL : L < 2 ^ 64) :
    (if BitVec.ult (BitVec.ofNat 64 L) (signExtend12 4) then (1 : BitVec 64) else 0) +
      signExtend12 (BitVec.ofInt 12 (-1)) = if L < 4 then 0#64 else BitVec.allOnes 64 := by
  rw [show signExtend12 (4 : BitVec 12) = BitVec.ofNat 64 4 by decide, fult_ofNat _ _ hL (by norm_num),
    show signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 by decide]
  by_cases h : L < 4
  · simp only [h, decide_true, ↓reduceIte]; decide
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; decide

theorem ext32g : signExtend12 (32 : BitVec 12) = 32#64 := by decide

theorem ext40g : signExtend12 (40 : BitVec 12) = 40#64 := by decide

theorem ext48g : signExtend12 (48 : BitVec 12) = 48#64 := by decide

theorem ext56g : signExtend12 (56 : BitVec 12) = 56#64 := by decide

def bit (c : Bool) : BitVec 64 := if c then 1 else 0

theorem carry_bit (x y : BitVec 64) :
    (bit ((x + y).ult y)).toNat = (x.toNat + y.toNat) / 2 ^ 64 := by
  unfold bit
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.ult, BitVec.toNat_add, decide_eq_true_eq]
  split_ifs with h <;> simp at h ⊢ <;> omega

theorem bit_le (c : Bool) : (bit c).toNat ≤ 1 := by
  unfold bit; split_ifs <;> simp

theorem ext64g : signExtend12 (64 : BitVec 12) = 64#64 := by decide

theorem ext72g : signExtend12 (72 : BitVec 12) = 72#64 := by decide

theorem ext5g : signExtend12 (5 : BitVec 12) = 5#64 := by decide

theorem big128 (A B : Nat) (pa : 2 ^ 64 ≤ A) (pb : 2 ^ 64 ≤ B) : 2 ^ 128 ≤ A * B := by
  have : 2 ^ 64 * 2 ^ 64 ≤ A * B := Nat.mul_le_mul pa pb
  omega

end HermiteSVP.RiscvCandidate.MulWide
