import Submission.Arithmetic

namespace HermiteSVP.Cramer

open RiscvZkvm.Rv64

/-- The sign is included here so all four wide products can be added. -/
def cofactor (B : Basis 4) (j : Fin 4) : ℤ :=
  (-1) ^ j.val * (B.submatrix Fin.succ j.succAbove).det

theorem expansion4 (B : Basis 4) :
    B.det = B 0 0 * cofactor B 0 + B 0 1 * cofactor B 1 +
      B 0 2 * cofactor B 2 + B 0 3 * cofactor B 3 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  unfold cofactor
  ring

theorem boundCofactor {B : Basis 4} (h : EntriesFit 17 B) (j : Fin 4) :
    |cofactor B j| ≤ 13510798882111488 := by
  rw [cofactor, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact bound3 (fun i k => h i.succ (j.succAbove k))

theorem bound4 {B : Basis 4} (h : EntriesFit 17 B) : |B.det| ≤ 7083549724304467820544 := by
  have term (j : Fin 4) : |B 0 j * cofactor B j| ≤ 1770887431076116955136 := by
    rw [abs_mul]
    exact mul_le_mul (entry h 0 j) (boundCofactor h j) (abs_nonneg _) (by decide)
  rw [expansion4]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (term 0) (term 1))) (term 2))) (term 3))

/-- Low and high halves use Euclidean division, including for negative values. -/
abbrev low (z : ℤ) : Word := BitVec.ofInt 64 z
abbrev high (z : ℤ) : Word := low (z / 18446744073709551616)
def carry (sum addend : Word) : Word := if sum.ult addend then 1 else 0

theorem mulHigh {x y : ℤ} (hx : (low x).toInt = x) (hy : (low y).toInt = y) :
    rv64_mulh (low x) (low y) = high (x * y) := by
  simp only [rv64_mulh, BitVec.signExtend, hx, hy, ← BitVec.ofInt_mul]
  generalize x * y = z
  unfold BitVec.truncate high low
  rw [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  change ((z % 340282366920938463463374607431768211456).toNat / 18446744073709551616) %
    18446744073709551616 = (z / 18446744073709551616 % 18446744073709551616).toNat
  omega

theorem addHigh (x y : ℤ) :
    high x + high y + carry (low (x + y)) (low y) = high (x + y) := by
  unfold carry high low
  simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofInt, BitVec.toNat_ofInt,
    ← BitVec.ofInt_add]
  split
  · rw [show (1 : Word) = BitVec.ofInt 64 1 by rfl, ← BitVec.ofInt_add]
    congr 1
    omega
  · rw [show (0 : Word) = BitVec.ofInt 64 0 by rfl, ← BitVec.ofInt_add]
    congr 1
    omega

theorem biasHigh (x : ℤ) :
    high x + carry (low (x + 262144)) (low x) = high (x + 262144) := by
  have h := addHigh 262144 x
  rw [add_comm (262144 : ℤ), show high 262144 = 0#64 by rfl, BitVec.zero_add] at h
  exact h

/-- Both halves are checked. The bound excludes wrap at either end of the
128-bit interval, even for determinants outside the signed 64-bit range. -/
theorem test4 {d : ℤ} (h : |d| ≤ 7083549724304467820544) :
    ((low (d + 262144) >>> 19) ||| high (d + 262144) = 0#64) ↔ Small d 262144 := by
  rw [abs_le] at h
  rw [BitVec.or_eq_zero_iff]
  simp only [high, low, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt]
  change ((d + 262144) % 18446744073709551616).toNat / 524288 = 0 ∧
    ((d + 262144) / 18446744073709551616 % 18446744073709551616).toNat = 0 ↔
    -262144 ≤ d ∧ d < 262144
  omega

end HermiteSVP.Cramer
