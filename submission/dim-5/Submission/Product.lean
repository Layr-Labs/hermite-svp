import Submission.Wide

namespace HermiteSVP.Cramer

open RiscvZkvm.Rv64

theorem subHigh (x y : ℤ) :
    high x - high y - carry (low x) (low y) = high (x - y) := by
  unfold carry high low
  simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofInt, BitVec.toNat_ofInt,
    ← encode_sub]
  split
  · rw [show (1 : Word) = BitVec.ofInt 64 1 by rfl, ← encode_sub]
    congr 1
    omega
  · rw [show (0 : Word) = BitVec.ofInt 64 0 by rfl, ← encode_sub]
    congr 1
    omega


/-- The low limb of y is unsigned. The high limb contributes exactly
x * floor(y / 2^64) to the upper product word, modulo 2^64. -/
theorem mixedHigh {x : ℤ} (hx : (low x).toInt = x) (y : ℤ) :
    rv64_mulhsu (low x) (low y) + low x * high y = high (x * y) := by
  let m : ℤ := 18446744073709551616
  have ext : (low y).zeroExtend 128 = BitVec.ofInt 128 (y % m) := by
    unfold BitVec.zeroExtend low m
    rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    change (y % 18446744073709551616).toNat % 340282366920938463463374607431768211456 =
      (y % 18446744073709551616 % 340282366920938463463374607431768211456).toNat
    omega
  have upper : rv64_mulhsu (low x) (low y) = high (x * (y % m)) := by
    simp only [rv64_mulhsu, BitVec.signExtend, hx, ext, ← BitVec.ofInt_mul]
    generalize x * (y % m) = z
    unfold BitVec.truncate high low
    rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    change ((z % 340282366920938463463374607431768211456).toNat / 18446744073709551616) %
      18446744073709551616 = (z / 18446744073709551616 % 18446744073709551616).toNat
    omega
  have decomp : x * y = x * (y % m) + x * (y / m) * m := by
    rw [mul_assoc x (y / m), mul_comm (y / m), ← mul_add, Int.emod_add_mul_ediv]
  rw [upper, decomp]
  unfold high low
  rw [← BitVec.ofInt_mul, ← BitVec.ofInt_add, Int.add_mul_ediv_right _ _ (by decide)]

theorem test5 {d : ℤ} (h : |d| ≤ 148552804714245632987894906880) :
    ((low (d + 524288) >>> 20) ||| high (d + 524288) = 0#64) ↔ Small d 524288 := by
  rw [abs_le] at h
  rw [BitVec.or_eq_zero_iff]
  simp only [high, low, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt]
  change ((d + 524288) % 18446744073709551616).toNat / 1048576 = 0 ∧
    ((d + 524288) / 18446744073709551616 % 18446744073709551616).toNat = 0 ↔
    -524288 ≤ d ∧ d < 524288
  omega

end HermiteSVP.Cramer
