import RiscvCandidate.MulFast6b
import RiscvCandidate.MulFast6c
import RiscvCandidate.MulFast6d
import RiscvCandidate.MulFast6e

/-!
Arithmetic for the sixth and seventh `mul64` fast paths: the machine words computed by the
three-word × four-word and two-word × four-word column schedules are the base-`2^64` digits of
the product, and the branch-free length words equal the canonical limb counts.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 500

theorem digits7 (P w0 w1 w2 w3 w4 w5 w6 : Nat) (h0 : w0 < 2 ^ 64) (h1 : w1 < 2 ^ 64) (h2 : w2 < 2 ^ 64)
    (h3 : w3 < 2 ^ 64) (h4 : w4 < 2 ^ 64) (h5 : w5 < 2 ^ 64)
    (e : P = w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + 2 ^ 192 * w3 + 2 ^ 256 * w4 + 2 ^ 320 * w5 + 2 ^ 384 * w6) :
    w0 = P % 2 ^ 64 ∧ w1 = P / 2 ^ 64 % 2 ^ 64 ∧ w2 = P / 2 ^ 128 % 2 ^ 64 ∧ w3 = P / 2 ^ 192 % 2 ^ 64 ∧
      w4 = P / 2 ^ 256 % 2 ^ 64 ∧ w5 = P / 2 ^ 320 % 2 ^ 64 ∧ w6 = P / 2 ^ 384 := by
  subst e; omega

theorem digits6' (P w0 w1 w2 w3 w4 w5 : Nat) (h0 : w0 < 2 ^ 64) (h1 : w1 < 2 ^ 64) (h2 : w2 < 2 ^ 64)
    (h3 : w3 < 2 ^ 64) (h4 : w4 < 2 ^ 64)
    (e : P = w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + 2 ^ 192 * w3 + 2 ^ 256 * w4 + 2 ^ 320 * w5) :
    w0 = P % 2 ^ 64 ∧ w1 = P / 2 ^ 64 % 2 ^ 64 ∧ w2 = P / 2 ^ 128 % 2 ^ 64 ∧ w3 = P / 2 ^ 192 % 2 ^ 64 ∧
      w4 = P / 2 ^ 256 % 2 ^ 64 ∧ w5 = P / 2 ^ 320 := by
  subst e; omega

/-- The seven machine words of the three-word × four-word schedule are the base-`2^64` digits. -/
theorem tf_words (a0 a1 a2 b0 b1 b2 b3 c : BitVec 64)
    (X00 X01 X02 X03 X10 X11 X12 X13 X20 X21 X22 X23 : Nat)
    (hc : c = tfC2 a0 a1 a2 b0 b1 b2)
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
    (P : Nat) (eP : P = X00 + 2 ^ 64 * (X01 + X10) + 2 ^ 128 * (X02 + X11 + X20) +
      2 ^ 192 * (X03 + X12 + X21) + 2 ^ 256 * (X13 + X22) + 2 ^ 320 * X23) (hP : P < 2 ^ 448) :
    (a0 * b0).toNat = P % 2 ^ 64 ∧
    (cW1 a0 a1 b0 b1).toNat = P / 2 ^ 64 % 2 ^ 64 ∧
    (tfW2 a0 a1 a2 b0 b1 b2).toNat = P / 2 ^ 128 % 2 ^ 64 ∧
    (tfW3 a0 a1 a2 b0 b1 b2 b3 c).toNat = P / 2 ^ 192 % 2 ^ 64 ∧
    (tfW4 a0 a1 a2 b0 b1 b2 b3 c).toNat = P / 2 ^ 256 % 2 ^ 64 ∧
    (tfW5 a0 a1 a2 b0 b1 b2 b3 c).toNat = P / 2 ^ 320 % 2 ^ 64 ∧
    (tfW6 a0 a1 a2 b0 b1 b2 b3 c).toNat = P / 2 ^ 384 := by
  have c1 : (cW1 a0 a1 b0 b1).toNat + 2 ^ 64 * (cC1 a0 a1 b0 b1).toNat =
      (rv64_mulhu a0 b0).toNat + (a0 * b1).toNat + ([a1 * b0].map BitVec.toNat).sum :=
    col_spec _ _ _ (by simp)
  have c2 : (tfW2 a0 a1 a2 b0 b1 b2).toNat + 2 ^ 64 * c.toNat =
      (rv64_mulhu a0 b1).toNat + (cC1 a0 a1 b0 b1).toNat + ((tfT2 a0 a1 a2 b0 b1 b2).map BitVec.toNat).sum := by
    rw [hc]; exact col_spec _ _ _ (by simp [tfT2])
  have c3 : (tfW3 a0 a1 a2 b0 b1 b2 b3 c).toNat + 2 ^ 64 * (tfC3 a0 a1 a2 b0 b1 b2 b3 c).toNat =
      (rv64_mulhu a0 b2).toNat + c.toNat + ((tfT3 a0 a1 a2 b0 b1 b2 b3).map BitVec.toNat).sum :=
    col_spec _ _ _ (by simp [tfT3])
  have c4 : (tfW4 a0 a1 a2 b0 b1 b2 b3 c).toNat + 2 ^ 64 * (tfC4 a0 a1 a2 b0 b1 b2 b3 c).toNat =
      (rv64_mulhu a0 b3).toNat + (tfC3 a0 a1 a2 b0 b1 b2 b3 c).toNat +
        ((tfT4 a1 a2 b1 b2 b3).map BitVec.toNat).sum :=
    col_spec _ _ _ (by simp [tfT4])
  have c5 : (tfW5 a0 a1 a2 b0 b1 b2 b3 c).toNat + 2 ^ 64 * (tfC5 a0 a1 a2 b0 b1 b2 b3 c).toNat =
      (rv64_mulhu a1 b3).toNat + (tfC4 a0 a1 a2 b0 b1 b2 b3 c).toNat +
        ([rv64_mulhu a2 b2, a2 * b3].map BitVec.toNat).sum :=
    col_spec _ _ _ (by simp)
  have c6 : (tfW6 a0 a1 a2 b0 b1 b2 b3 c).toNat =
      ((rv64_mulhu a2 b3).toNat + (tfC5 a0 a1 a2 b0 b1 b2 b3 c).toNat) % 2 ^ 64 := by
    unfold tfW6; rw [BitVec.toNat_add]
  simp only [tfT2, tfT3, tfT4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at c1 c2 c3 c4 c5
  rw [h00, l01, l10] at c1
  rw [h01, h10, l02, l11, l20] at c2
  rw [h02, h11, h20, l03, l12, l21] at c3
  rw [h03, h12, h21, l13, l22] at c4
  rw [h13, h22, l23] at c5
  rw [h23] at c6
  generalize (cC1 a0 a1 b0 b1).toNat = C1 at *
  generalize c.toNat = C2 at *
  generalize (tfC3 a0 a1 a2 b0 b1 b2 b3 c).toNat = C3 at *
  generalize (tfC4 a0 a1 a2 b0 b1 b2 b3 c).toNat = C4 at *
  generalize (tfC5 a0 a1 a2 b0 b1 b2 b3 c).toNat = C5 at *
  have w1 := (cW1 a0 a1 b0 b1).isLt
  have w2 := (tfW2 a0 a1 a2 b0 b1 b2).isLt
  have w3 := (tfW3 a0 a1 a2 b0 b1 b2 b3 c).isLt
  have w4 := (tfW4 a0 a1 a2 b0 b1 b2 b3 c).isLt
  have w5 := (tfW5 a0 a1 a2 b0 b1 b2 b3 c).isLt
  generalize (cW1 a0 a1 b0 b1).toNat = W1 at *
  generalize (tfW2 a0 a1 a2 b0 b1 b2).toNat = W2 at *
  generalize (tfW3 a0 a1 a2 b0 b1 b2 b3 c).toNat = W3 at *
  generalize (tfW4 a0 a1 a2 b0 b1 b2 b3 c).toNat = W4 at *
  generalize (tfW5 a0 a1 a2 b0 b1 b2 b3 c).toNat = W5 at *
  generalize (tfW6 a0 a1 a2 b0 b1 b2 b3 c).toNat = W6 at *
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
  subst e00 e01 e02 e03 e10 e11 e12 e13 e20 e21 e22 e23
  have key : P = r00 + 2 ^ 64 * W1 + 2 ^ 128 * W2 + 2 ^ 192 * W3 + 2 ^ 256 * W4 + 2 ^ 320 * W5 +
      2 ^ 384 * (q23 + C5) := by
    rw [eP]; omega
  have top : q23 + C5 < 2 ^ 64 := by
    by_contra hc'
    have : 2 ^ 384 * 2 ^ 64 ≤ 2 ^ 384 * (q23 + C5) := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [Nat.mod_eq_of_lt top] at c6
  rw [c6]
  exact digits7 P r00 W1 W2 W3 W4 W5 (q23 + C5) m00 w1 w2 w3 w4 w5 key

/-- The six machine words of the two-word × four-word schedule are the base-`2^64` digits. -/
theorem df_words (a0 a1 b0 b1 b2 b3 c : BitVec 64) (X00 X01 X02 X03 X10 X11 X12 X13 : Nat)
    (hc : c = dfC3 a0 a1 b0 b1 b2 b3)
    (l00 : (a0 * b0).toNat = X00 % 2 ^ 64) (h00 : (rv64_mulhu a0 b0).toNat = X00 / 2 ^ 64)
    (l01 : (a0 * b1).toNat = X01 % 2 ^ 64) (h01 : (rv64_mulhu a0 b1).toNat = X01 / 2 ^ 64)
    (l02 : (a0 * b2).toNat = X02 % 2 ^ 64) (h02 : (rv64_mulhu a0 b2).toNat = X02 / 2 ^ 64)
    (l03 : (a0 * b3).toNat = X03 % 2 ^ 64) (h03 : (rv64_mulhu a0 b3).toNat = X03 / 2 ^ 64)
    (l10 : (a1 * b0).toNat = X10 % 2 ^ 64) (h10 : (rv64_mulhu a1 b0).toNat = X10 / 2 ^ 64)
    (l11 : (a1 * b1).toNat = X11 % 2 ^ 64) (h11 : (rv64_mulhu a1 b1).toNat = X11 / 2 ^ 64)
    (l12 : (a1 * b2).toNat = X12 % 2 ^ 64) (h12 : (rv64_mulhu a1 b2).toNat = X12 / 2 ^ 64)
    (l13 : (a1 * b3).toNat = X13 % 2 ^ 64) (h13 : (rv64_mulhu a1 b3).toNat = X13 / 2 ^ 64)
    (P : Nat) (eP : P = X00 + 2 ^ 64 * (X01 + X10) + 2 ^ 128 * (X02 + X11) +
      2 ^ 192 * (X03 + X12) + 2 ^ 256 * X13) (hP : P < 2 ^ 384) :
    (a0 * b0).toNat = P % 2 ^ 64 ∧
    (cW1 a0 a1 b0 b1).toNat = P / 2 ^ 64 % 2 ^ 64 ∧
    (dfW2 a0 a1 b0 b1 b2).toNat = P / 2 ^ 128 % 2 ^ 64 ∧
    (dfW3 a0 a1 b0 b1 b2 b3).toNat = P / 2 ^ 192 % 2 ^ 64 ∧
    (dfW4 a0 a1 b2 b3 c).toNat = P / 2 ^ 256 % 2 ^ 64 ∧
    (dfW5 a0 a1 b2 b3 c).toNat = P / 2 ^ 320 := by
  have c1 : (cW1 a0 a1 b0 b1).toNat + 2 ^ 64 * (cC1 a0 a1 b0 b1).toNat =
      (rv64_mulhu a0 b0).toNat + (a0 * b1).toNat + ([a1 * b0].map BitVec.toNat).sum :=
    col_spec _ _ _ (by simp)
  have c2 : (dfW2 a0 a1 b0 b1 b2).toNat + 2 ^ 64 * (dfC2 a0 a1 b0 b1 b2).toNat =
      (rv64_mulhu a0 b1).toNat + (cC1 a0 a1 b0 b1).toNat + ((dfT2 a0 a1 b0 b1 b2).map BitVec.toNat).sum :=
    col_spec _ _ _ (by simp [dfT2])
  have c3 : (dfW3 a0 a1 b0 b1 b2 b3).toNat + 2 ^ 64 * c.toNat =
      (rv64_mulhu a0 b2).toNat + (dfC2 a0 a1 b0 b1 b2).toNat + ((dfT3 a0 a1 b1 b2 b3).map BitVec.toNat).sum := by
    rw [hc]; exact col_spec _ _ _ (by simp [dfT3])
  have c4 : (dfW4 a0 a1 b2 b3 c).toNat + 2 ^ 64 * (dfC4 a0 a1 b2 b3 c).toNat =
      (rv64_mulhu a0 b3).toNat + c.toNat + ([rv64_mulhu a1 b2, a1 * b3].map BitVec.toNat).sum :=
    col_spec _ _ _ (by simp)
  have c5 : (dfW5 a0 a1 b2 b3 c).toNat =
      ((rv64_mulhu a1 b3).toNat + (dfC4 a0 a1 b2 b3 c).toNat) % 2 ^ 64 := by
    unfold dfW5; rw [BitVec.toNat_add]
  simp only [dfT2, dfT3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at c1 c2 c3 c4
  rw [h00, l01, l10] at c1
  rw [h01, h10, l02, l11] at c2
  rw [h02, h11, l03, l12] at c3
  rw [h03, h12, l13] at c4
  rw [h13] at c5
  generalize (cC1 a0 a1 b0 b1).toNat = C1 at *
  generalize (dfC2 a0 a1 b0 b1 b2).toNat = C2 at *
  generalize c.toNat = C3 at *
  generalize (dfC4 a0 a1 b2 b3 c).toNat = C4 at *
  have w1 := (cW1 a0 a1 b0 b1).isLt
  have w2 := (dfW2 a0 a1 b0 b1 b2).isLt
  have w3 := (dfW3 a0 a1 b0 b1 b2 b3).isLt
  have w4 := (dfW4 a0 a1 b2 b3 c).isLt
  generalize (cW1 a0 a1 b0 b1).toNat = W1 at *
  generalize (dfW2 a0 a1 b0 b1 b2).toNat = W2 at *
  generalize (dfW3 a0 a1 b0 b1 b2 b3).toNat = W3 at *
  generalize (dfW4 a0 a1 b2 b3 c).toNat = W4 at *
  generalize (dfW5 a0 a1 b2 b3 c).toNat = W5 at *
  rw [l00]
  have e00 := Nat.div_add_mod X00 (2 ^ 64)
  have e01 := Nat.div_add_mod X01 (2 ^ 64)
  have e02 := Nat.div_add_mod X02 (2 ^ 64)
  have e03 := Nat.div_add_mod X03 (2 ^ 64)
  have e10 := Nat.div_add_mod X10 (2 ^ 64)
  have e11 := Nat.div_add_mod X11 (2 ^ 64)
  have e12 := Nat.div_add_mod X12 (2 ^ 64)
  have e13 := Nat.div_add_mod X13 (2 ^ 64)
  generalize X00 / 2 ^ 64 = q00 at *
  generalize X01 / 2 ^ 64 = q01 at *
  generalize X02 / 2 ^ 64 = q02 at *
  generalize X03 / 2 ^ 64 = q03 at *
  generalize X10 / 2 ^ 64 = q10 at *
  generalize X11 / 2 ^ 64 = q11 at *
  generalize X12 / 2 ^ 64 = q12 at *
  generalize X13 / 2 ^ 64 = q13 at *
  have m00 := Nat.mod_lt X00 (show 0 < 2 ^ 64 by norm_num)
  generalize X00 % 2 ^ 64 = r00 at *
  generalize X01 % 2 ^ 64 = r01 at *
  generalize X02 % 2 ^ 64 = r02 at *
  generalize X03 % 2 ^ 64 = r03 at *
  generalize X10 % 2 ^ 64 = r10 at *
  generalize X11 % 2 ^ 64 = r11 at *
  generalize X12 % 2 ^ 64 = r12 at *
  generalize X13 % 2 ^ 64 = r13 at *
  subst e00 e01 e02 e03 e10 e11 e12 e13
  have key : P = r00 + 2 ^ 64 * W1 + 2 ^ 128 * W2 + 2 ^ 192 * W3 + 2 ^ 256 * W4 + 2 ^ 320 * (q13 + C4) := by
    rw [eP]; omega
  have top : q13 + C4 < 2 ^ 64 := by
    by_contra hc'
    have : 2 ^ 320 * 2 ^ 64 ≤ 2 ^ 320 * (q13 + C4) := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [Nat.mod_eq_of_lt top] at c5
  rw [c5]
  exact digits6' P r00 W1 W2 W3 W4 (q13 + C4) m00 w1 w2 w3 w4 key

/-- The tail's length word for the three-word × four-word path. -/
theorem tf_len (w5 w6 : BitVec 64) (Q : Nat) (hQ : Q < 2 ^ 128)
    (hlo : w5.toNat = Q % 2 ^ 64) (hhi : w6.toNat = Q / 2 ^ 64) :
    tfLenE w5 w6 = BitVec.ofNat 64 (fastLength Q + 10) := by
  have h := flen_word w5 w6 Q hQ hlo hhi
  rw [fshr32, fshr32] at h
  unfold tfLenE
  rw [show signExtend12 (11 : BitVec 12) = signExtend12 1 + 10#64 by decide, ← BitVec.add_assoc, h,
    BitVec.ofNat_add_ofNat]

def dfLen (P : Nat) : Nat :=
  7 + (if 2 ^ 224 ≤ P then 1 else 0) + (if 2 ^ 256 ≤ P then 1 else 0) + (if 2 ^ 288 ≤ P then 1 else 0) +
    (if 2 ^ 320 ≤ P then 1 else 0) + (if 2 ^ 352 ≤ P then 1 else 0)

theorem ind_eq (x : BitVec 64) (c : Prop) [Decidable c] (h : 0 < x.toNat ↔ c) :
    (if (0#64).ult x = true then (1 : BitVec 64) else 0) = BitVec.ofNat 64 (if c then 1 else 0) := by
  apply BitVec.eq_of_toNat_eq
  rw [ind_word x c h, BitVec.toNat_ofNat]
  split_ifs <;> rfl

/-- The tail's length word for the two-word × four-word path. -/
theorem df_len (h w4 w5 : BitVec 64) (P : Nat) (hP : P < 2 ^ 384)
    (hh : h.toNat = P / 2 ^ 192 % 2 ^ 64 / 2 ^ 32)
    (h4 : w4.toNat = P / 2 ^ 256 % 2 ^ 64) (h5 : w5.toNat = P / 2 ^ 320) :
    dfLenE h w4 w5 = BitVec.ofNat 64 (dfLen P) := by
  have hw5 : (BitVec.ofNat 64 (w5.toNat / 2 ^ 32)).toNat = P / 2 ^ 352 := by
    rw [BitVec.toNat_ofNat, h5]; omega
  have hw4 : (BitVec.ofNat 64 (w4.toNat / 2 ^ 32)).toNat = P / 2 ^ 256 % 2 ^ 64 / 2 ^ 32 := by
    rw [BitVec.toNat_ofNat, h4]; omega
  unfold dfLenE dfLen
  rw [ind_eq ((h ||| w4) ||| w5) (2 ^ 224 ≤ P) (by
      simp only [BitVec.toNat_or, fpos_or, hh, h4, h5]; omega),
    ind_eq (w4 ||| w5) (2 ^ 256 ≤ P) (by simp only [BitVec.toNat_or, fpos_or, h4, h5]; omega),
    ind_eq (BitVec.ofNat 64 (w4.toNat / 2 ^ 32) ||| w5) (2 ^ 288 ≤ P) (by
      simp only [BitVec.toNat_or, fpos_or, hw4, h5]; omega),
    ind_eq w5 (2 ^ 320 ≤ P) (by rw [h5]; omega),
    ind_eq (BitVec.ofNat 64 (w5.toNat / 2 ^ 32)) (2 ^ 352 ≤ P) (by rw [hw5]; omega),
    show signExtend12 (7 : BitVec 12) = BitVec.ofNat 64 7 by decide]
  simp only [BitVec.ofNat_add_ofNat]
  congr 1
  omega

theorem len_le_of (P n m : Nat) (hn : 1 ≤ n) (lo : 2 ^ (32 * (n - 1)) ≤ P) (hi : P < 2 ^ (32 * m)) :
    n ≤ m := by
  by_contra h
  have : 2 ^ (32 * m) ≤ 2 ^ (32 * (n - 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem tf_bounds (P : Nat) (lo : 2 ^ 320 ≤ P) (hi : P < 2 ^ 448) :
    2 ^ (32 * (fastLength (P / 2 ^ 320) + 10 - 1)) ≤ P ∧ P < 2 ^ (32 * (fastLength (P / 2 ^ 320) + 10)) := by
  unfold fastLength
  split_ifs <;> norm_num <;> omega

theorem df_bounds (P : Nat) (lo : 2 ^ 192 ≤ P) (hi : P < 2 ^ 384) :
    2 ^ (32 * (dfLen P - 1)) ≤ P ∧ P < 2 ^ (32 * dfLen P) := by
  unfold dfLen
  split_ifs <;> norm_num <;> omega

theorem prod_expand34 (A0 A1 A2 B0 B1 B2 B3 : Nat) :
    (A0 + 2 ^ 64 * A1 + 2 ^ 128 * A2) * (B0 + 2 ^ 64 * B1 + 2 ^ 128 * B2 + 2 ^ 192 * B3) =
      A0 * B0 + 2 ^ 64 * (A0 * B1 + A1 * B0) + 2 ^ 128 * (A0 * B2 + A1 * B1 + A2 * B0) +
      2 ^ 192 * (A0 * B3 + A1 * B2 + A2 * B1) + 2 ^ 256 * (A1 * B3 + A2 * B2) + 2 ^ 320 * (A2 * B3) := by
  ring

theorem prod_expand24 (A0 A1 B0 B1 B2 B3 : Nat) :
    (A0 + 2 ^ 64 * A1) * (B0 + 2 ^ 64 * B1 + 2 ^ 128 * B2 + 2 ^ 192 * B3) =
      A0 * B0 + 2 ^ 64 * (A0 * B1 + A1 * B0) + 2 ^ 128 * (A0 * B2 + A1 * B1) +
      2 ^ 192 * (A0 * B3 + A1 * B2) + 2 ^ 256 * (A1 * B3) := by
  ring

theorem prod_lt (A B a b : Nat) (hA : A < 2 ^ a) (hB : B < 2 ^ b) : A * B < 2 ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_lt_mul'' hA hB

theorem prod_ge (A B a b : Nat) (hA : 2 ^ a ≤ A) (hB : 2 ^ b ≤ B) : 2 ^ (a + b) ≤ A * B := by
  rw [pow_add]; exact Nat.mul_le_mul hA hB

end HermiteSVP.RiscvCandidate.MulWide
