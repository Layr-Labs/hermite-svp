import RiscvCandidate.MulFast7e

/-!
Arithmetic for the eighth `mul64` fast path: the eight machine words computed by the four-word ×
four-word column schedule are the base-`2^64` digits of the product, and the branch-free length
word equals the canonical limb count.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

theorem digits8 (P w0 w1 w2 w3 w4 w5 w6 w7 : Nat) (h0 : w0 < 2 ^ 64) (h1 : w1 < 2 ^ 64) (h2 : w2 < 2 ^ 64)
    (h3 : w3 < 2 ^ 64) (h4 : w4 < 2 ^ 64) (h5 : w5 < 2 ^ 64) (h6 : w6 < 2 ^ 64)
    (e : P = w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + 2 ^ 192 * w3 + 2 ^ 256 * w4 + 2 ^ 320 * w5 + 2 ^ 384 * w6 +
      2 ^ 448 * w7) :
    w0 = P % 2 ^ 64 ∧ w1 = P / 2 ^ 64 % 2 ^ 64 ∧ w2 = P / 2 ^ 128 % 2 ^ 64 ∧ w3 = P / 2 ^ 192 % 2 ^ 64 ∧
      w4 = P / 2 ^ 256 % 2 ^ 64 ∧ w5 = P / 2 ^ 320 % 2 ^ 64 ∧ w6 = P / 2 ^ 384 % 2 ^ 64 ∧ w7 = P / 2 ^ 448 := by
  subst e; omega

/-- The eight machine words of the four-word × four-word schedule are the base-`2^64` digits. -/
theorem ff_words (a0 a1 a2 a3 b0 b1 b2 b3 c : BitVec 64)
    (X00 X01 X02 X03 X10 X11 X12 X13 X20 X21 X22 X23 X30 X31 X32 X33 : Nat)
    (hc : c = fC3 a0 a1 a2 a3 b0 b1 b2 b3)
    (l00 : (a0 * b0).toNat = X00 % 2 ^ 64) (h00 : (rv64_mulhu a0 b0).toNat = X00 / 2 ^ 64)
    (l01 : (a0 * b1).toNat = X01 % 2 ^ 64) (h01 : (rv64_mulhu a0 b1).toNat = X01 / 2 ^ 64)
    (l02 : (a0 * b2).toNat = X02 % 2 ^ 64) (h02 : (rv64_mulhu a0 b2).toNat = X02 / 2 ^ 64)
    (l03 : (a0 * b3).toNat = X03 % 2 ^ 64) (h03 : (rv64_mulhu a0 b3).toNat = X03 / 2 ^ 64)
    (l10 : (a1 * b0).toNat = X10 % 2 ^ 64) (h10 : (rv64_mulhu a1 b0).toNat = X10 / 2 ^ 64)
    (l11 : (a1 * b1).toNat = X11 % 2 ^ 64) (h11 : (rv64_mulhu a1 b1).toNat = X11 / 2 ^ 64)
    (l12 : (a1 * b2).toNat = X12 % 2 ^ 64) (h12 : (rv64_mulhu a1 b2).toNat = X12 / 2 ^ 64)
    (l13 : (a1 * b3).toNat = X13 % 2 ^ 64) (h13 : (rv64_mulhu a1 b3).toNat = X13 / 2 ^ 64)
    (l20 : (a2 * b0).toNat = X20 % 2 ^ 64) (h20 : (rv64_mulhu a2 b0).toNat = X20 / 2 ^ 64)
    (l21 : (a2 * b1).toNat = X21 % 2 ^ 64) (h21 : (rv64_mulhu a2 b1).toNat = X21 / 2 ^ 64)
    (l22 : (a2 * b2).toNat = X22 % 2 ^ 64) (h22 : (rv64_mulhu a2 b2).toNat = X22 / 2 ^ 64)
    (l23 : (a2 * b3).toNat = X23 % 2 ^ 64) (h23 : (rv64_mulhu a2 b3).toNat = X23 / 2 ^ 64)
    (l30 : (a3 * b0).toNat = X30 % 2 ^ 64) (h30 : (rv64_mulhu a3 b0).toNat = X30 / 2 ^ 64)
    (l31 : (a3 * b1).toNat = X31 % 2 ^ 64) (h31 : (rv64_mulhu a3 b1).toNat = X31 / 2 ^ 64)
    (l32 : (a3 * b2).toNat = X32 % 2 ^ 64) (h32 : (rv64_mulhu a3 b2).toNat = X32 / 2 ^ 64)
    (l33 : (a3 * b3).toNat = X33 % 2 ^ 64) (h33 : (rv64_mulhu a3 b3).toNat = X33 / 2 ^ 64)
    (P : Nat) (eP : P = X00 + 2 ^ 64 * (X01 + X10) + 2 ^ 128 * (X02 + X11 + X20) + 2 ^ 192 * (X03 + X12 + X21 + X30) + 2 ^ 256 * (X13 + X22 + X31) + 2 ^ 320 * (X23 + X32) + 2 ^ 384 * (X33)) (hP : P < 2 ^ 512) :
    (a0 * b0).toNat = P % 2 ^ 64 ∧
    (fW1 a0 a1 b0 b1).toNat = P / 2 ^ 64 % 2 ^ 64 ∧
    (fW2 a0 a1 a2 b0 b1 b2).toNat = P / 2 ^ 128 % 2 ^ 64 ∧
    (fW3 a0 a1 a2 a3 b0 b1 b2 b3).toNat = P / 2 ^ 192 % 2 ^ 64 ∧
    (fW4 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat = P / 2 ^ 256 % 2 ^ 64 ∧
    (fW5 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat = P / 2 ^ 320 % 2 ^ 64 ∧
    (fW6 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat = P / 2 ^ 384 % 2 ^ 64 ∧
    (fW7 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat = P / 2 ^ 448 := by
  have c1 : (fW1 a0 a1 b0 b1).toNat + 2 ^ 64 * (fC1 a0 a1 b0 b1).toNat =
      (rv64_mulhu a0 b0).toNat + (a0 * b1).toNat + ([a1 * b0].map BitVec.toNat).sum :=
    col_spec _ _ _ (by simp)
  have c2 : (fW2 a0 a1 a2 b0 b1 b2).toNat + 2 ^ 64 * (fC2 a0 a1 a2 b0 b1 b2).toNat =
      (rv64_mulhu a0 b1).toNat + (fC1 a0 a1 b0 b1).toNat + ((fT2 a0 a1 a2 b0 b1 b2).map BitVec.toNat).sum :=
    col_spec _ _ _ (by simp [fT2])
  have c3 : (fW3 a0 a1 a2 a3 b0 b1 b2 b3).toNat + 2 ^ 64 * c.toNat =
      (rv64_mulhu a0 b2).toNat + (fC2 a0 a1 a2 b0 b1 b2).toNat + ((fT3 a0 a1 a2 a3 b0 b1 b2 b3).map BitVec.toNat).sum := by
    rw [hc]; exact col_spec _ _ _ (by simp [fT3])
  have c4 : (fW4 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat + 2 ^ 64 * (fC4 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat =
      (rv64_mulhu a0 b3).toNat + c.toNat + ((fT4 a1 a2 a3 b0 b1 b2 b3).map BitVec.toNat).sum :=
    col_spec _ _ _ (by simp [fT4])
  have c5 : (fW5 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat + 2 ^ 64 * (fC5 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat =
      (rv64_mulhu a1 b3).toNat + (fC4 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat + ((fT5 a2 a3 b1 b2 b3).map BitVec.toNat).sum :=
    col_spec _ _ _ (by simp [fT5])
  have c6 : (fW6 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat + 2 ^ 64 * (fC6 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat =
      (rv64_mulhu a2 b3).toNat + (fC5 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat + ([rv64_mulhu a3 b2, a3 * b3].map BitVec.toNat).sum :=
    col_spec _ _ _ (by simp)
  have c7 : (fW7 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat = ((rv64_mulhu a3 b3).toNat + (fC6 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat) % 2 ^ 64 := by
    unfold fW7; rw [BitVec.toNat_add]
  simp only [fT2, fT3, fT4, fT5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at c1 c2 c3 c4 c5 c6
  rw [h00, l01, l10] at c1
  rw [h01, h10, l02, l11, l20] at c2
  rw [h02, h11, h20, l03, l12, l21, l30] at c3
  rw [h03, h12, h21, h30, l13, l22, l31] at c4
  rw [h13, h22, h31, l23, l32] at c5
  rw [h23, h32, l33] at c6
  rw [h33] at c7
  generalize (fC1 a0 a1 b0 b1).toNat = C1 at *
  generalize (fC2 a0 a1 a2 b0 b1 b2).toNat = C2 at *
  generalize c.toNat = C3 at *
  generalize (fC4 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat = C4 at *
  generalize (fC5 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat = C5 at *
  generalize (fC6 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat = C6 at *
  have w1 := (fW1 a0 a1 b0 b1).isLt
  have w2 := (fW2 a0 a1 a2 b0 b1 b2).isLt
  have w3 := (fW3 a0 a1 a2 a3 b0 b1 b2 b3).isLt
  have w4 := (fW4 a0 a1 a2 a3 b0 b1 b2 b3 c).isLt
  have w5 := (fW5 a0 a1 a2 a3 b0 b1 b2 b3 c).isLt
  have w6 := (fW6 a0 a1 a2 a3 b0 b1 b2 b3 c).isLt
  generalize (fW1 a0 a1 b0 b1).toNat = W1 at *
  generalize (fW2 a0 a1 a2 b0 b1 b2).toNat = W2 at *
  generalize (fW3 a0 a1 a2 a3 b0 b1 b2 b3).toNat = W3 at *
  generalize (fW4 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat = W4 at *
  generalize (fW5 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat = W5 at *
  generalize (fW6 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat = W6 at *
  generalize (fW7 a0 a1 a2 a3 b0 b1 b2 b3 c).toNat = W7 at *
  rw [l00]
  have e00 := Nat.div_add_mod X00 (2 ^ 64)
  have e01 := Nat.div_add_mod X01 (2 ^ 64)
  have e02 := Nat.div_add_mod X02 (2 ^ 64)
  have e03 := Nat.div_add_mod X03 (2 ^ 64)
  have e10 := Nat.div_add_mod X10 (2 ^ 64)
  have e11 := Nat.div_add_mod X11 (2 ^ 64)
  have e12 := Nat.div_add_mod X12 (2 ^ 64)
  have e13 := Nat.div_add_mod X13 (2 ^ 64)
  have e20 := Nat.div_add_mod X20 (2 ^ 64)
  have e21 := Nat.div_add_mod X21 (2 ^ 64)
  have e22 := Nat.div_add_mod X22 (2 ^ 64)
  have e23 := Nat.div_add_mod X23 (2 ^ 64)
  have e30 := Nat.div_add_mod X30 (2 ^ 64)
  have e31 := Nat.div_add_mod X31 (2 ^ 64)
  have e32 := Nat.div_add_mod X32 (2 ^ 64)
  have e33 := Nat.div_add_mod X33 (2 ^ 64)
  generalize X00 / 2 ^ 64 = q00 at *
  generalize X01 / 2 ^ 64 = q01 at *
  generalize X02 / 2 ^ 64 = q02 at *
  generalize X03 / 2 ^ 64 = q03 at *
  generalize X10 / 2 ^ 64 = q10 at *
  generalize X11 / 2 ^ 64 = q11 at *
  generalize X12 / 2 ^ 64 = q12 at *
  generalize X13 / 2 ^ 64 = q13 at *
  generalize X20 / 2 ^ 64 = q20 at *
  generalize X21 / 2 ^ 64 = q21 at *
  generalize X22 / 2 ^ 64 = q22 at *
  generalize X23 / 2 ^ 64 = q23 at *
  generalize X30 / 2 ^ 64 = q30 at *
  generalize X31 / 2 ^ 64 = q31 at *
  generalize X32 / 2 ^ 64 = q32 at *
  generalize X33 / 2 ^ 64 = q33 at *
  have m00 := Nat.mod_lt X00 (show 0 < 2 ^ 64 by norm_num)
  generalize X00 % 2 ^ 64 = r00 at *
  generalize X01 % 2 ^ 64 = r01 at *
  generalize X02 % 2 ^ 64 = r02 at *
  generalize X03 % 2 ^ 64 = r03 at *
  generalize X10 % 2 ^ 64 = r10 at *
  generalize X11 % 2 ^ 64 = r11 at *
  generalize X12 % 2 ^ 64 = r12 at *
  generalize X13 % 2 ^ 64 = r13 at *
  generalize X20 % 2 ^ 64 = r20 at *
  generalize X21 % 2 ^ 64 = r21 at *
  generalize X22 % 2 ^ 64 = r22 at *
  generalize X23 % 2 ^ 64 = r23 at *
  generalize X30 % 2 ^ 64 = r30 at *
  generalize X31 % 2 ^ 64 = r31 at *
  generalize X32 % 2 ^ 64 = r32 at *
  generalize X33 % 2 ^ 64 = r33 at *
  subst e00 e01 e02 e03 e10 e11 e12 e13 e20 e21 e22 e23 e30 e31 e32 e33
  have key : P = r00 + 2 ^ 64 * W1 + 2 ^ 128 * W2 + 2 ^ 192 * W3 + 2 ^ 256 * W4 + 2 ^ 320 * W5 +
      2 ^ 384 * W6 + 2 ^ 448 * (q33 + C6) := by
    rw [eP]; omega
  have top : q33 + C6 < 2 ^ 64 := by
    by_contra hc'
    have : 2 ^ 448 * 2 ^ 64 ≤ 2 ^ 448 * (q33 + C6) := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [Nat.mod_eq_of_lt top] at c7
  rw [c7]
  exact digits8 P r00 W1 W2 W3 W4 W5 W6 (q33 + C6) m00 w1 w2 w3 w4 w5 w6 key

/-- The tail's length word for the four-word × four-word path. -/
theorem ff_len (w6 w7 : BitVec 64) (Q : Nat) (hQ : Q < 2 ^ 128)
    (hlo : w6.toNat = Q % 2 ^ 64) (hhi : w7.toNat = Q / 2 ^ 64) :
    ffLenE w6 w7 = BitVec.ofNat 64 (fastLength Q + 12) := by
  have h := flen_word w6 w7 Q hQ hlo hhi
  rw [fshr32, fshr32] at h
  unfold ffLenE
  rw [show signExtend12 (13 : BitVec 12) = signExtend12 1 + 12#64 by decide, ← BitVec.add_assoc, h,
    BitVec.ofNat_add_ofNat]

theorem ff_bounds (P : Nat) (lo : 2 ^ 384 ≤ P) (hi : P < 2 ^ 512) :
    2 ^ (32 * (fastLength (P / 2 ^ 384) + 12 - 1)) ≤ P ∧ P < 2 ^ (32 * (fastLength (P / 2 ^ 384) + 12)) := by
  unfold fastLength
  split_ifs <;> norm_num <;> omega

theorem prod_expand44 (A0 A1 A2 A3 B0 B1 B2 B3 : Nat) :
    (A0 + 2 ^ 64 * A1 + 2 ^ 128 * A2 + 2 ^ 192 * A3) * (B0 + 2 ^ 64 * B1 + 2 ^ 128 * B2 + 2 ^ 192 * B3) =
      A0 * B0 + 2 ^ 64 * (A0 * B1 + A1 * B0) + 2 ^ 128 * (A0 * B2 + A1 * B1 + A2 * B0) +
      2 ^ 192 * (A0 * B3 + A1 * B2 + A2 * B1 + A3 * B0) + 2 ^ 256 * (A1 * B3 + A2 * B2 + A3 * B1) +
      2 ^ 320 * (A2 * B3 + A3 * B2) + 2 ^ 384 * (A3 * B3) := by
  ring

end HermiteSVP.RiscvCandidate.MulWide
