import Challenge

namespace HermiteSVP.Cramer

def Small (d t : ℤ) : Prop := -t ≤ d ∧ d < t

theorem entry {k : Nat} {B : Basis k} (h : EntriesFit 18 B) (i j : Fin k) :
    |B i j| ≤ 262144 := by
  rw [abs_le]
  have e := h i j
  omega

private theorem minor {a b c d : ℤ}
    (ha : |a| ≤ 262144) (hb : |b| ≤ 262144) (hc : |c| ≤ 262144) (hd : |d| ≤ 262144) :
    |a * d - b * c| ≤ 137438953472 := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha hd (abs_nonneg _) (by decide))
    (mul_le_mul hb hc (abs_nonneg _) (by decide))

theorem bound2 {B : Basis 2} (h : EntriesFit 18 B) : |B.det| ≤ 137438953472 := by
  rw [Matrix.det_fin_two]
  exact minor (entry h _ _) (entry h _ _) (entry h _ _) (entry h _ _)

theorem expansion (B : Basis 3) :
    B.det = B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) -
            B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0) +
            B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0) := by
  rw [Matrix.det_fin_three]
  ring

theorem bound3 {B : Basis 3} (h : EntriesFit 18 B) : |B.det| ≤ 108086391056891904 := by
  have term (i j k : Fin 3) :
      |B 0 i * (B 1 j * B 2 k - B 1 k * B 2 j)| ≤ 36028797018963968 := by
    rw [abs_mul]
    exact mul_le_mul (entry h 0 i)
      (minor (entry h _ _) (entry h _ _) (entry h _ _) (entry h _ _))
      (abs_nonneg _) (by decide)
  rw [expansion]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (term 0 1 2) (term 1 0 2))) (term 2 0 1))

/-- Shift the signed interval to start at zero. Negative values below the
interval wrap to the high end of the unsigned word, so cannot pass the test. -/
theorem test2 {d : ℤ} (h : |d| ≤ 137438953472) :
    ((BitVec.ofInt 64 d + BitVec.ofInt 64 262144) >>> 19 = 0#64) ↔ Small d 262144 := by
  rw [abs_le] at h
  rw [← BitVec.ofInt_add, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt]
  change ((d + 262144) % 18446744073709551616).toNat / 524288 = 0 ↔ -262144 ≤ d ∧ d < 262144
  omega

theorem test3 {d : ℤ} (h : |d| ≤ 108086391056891904) :
    ((BitVec.ofInt 64 d + BitVec.ofInt 64 524288) >>> 20 = 0#64) ↔ Small d 524288 := by
  rw [abs_le] at h
  rw [← BitVec.ofInt_add, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt]
  change ((d + 524288) % 18446744073709551616).toNat / 1048576 = 0 ↔ -524288 ≤ d ∧ d < 524288
  omega

theorem encode_sub (x y : ℤ) :
    BitVec.ofInt 64 (x - y) = BitVec.ofInt 64 x - BitVec.ofInt 64 y := by
  rw [sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

end HermiteSVP.Cramer
