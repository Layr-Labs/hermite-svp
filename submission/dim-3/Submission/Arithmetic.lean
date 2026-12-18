import Challenge

namespace HermiteSVP.Cramer

def Small (d t : ℤ) : Prop := -t ≤ d ∧ d < t

theorem entry {k : Nat} {B : Basis k} (h : EntriesFit 17 B) (i j : Fin k) :
    |B i j| ≤ 131072 := by
  rw [abs_le]
  have e := h i j
  omega

private theorem minor {a b c d : ℤ}
    (ha : |a| ≤ 131072) (hb : |b| ≤ 131072) (hc : |c| ≤ 131072) (hd : |d| ≤ 131072) :
    |a * d - b * c| ≤ 34359738368 := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul ha hd (abs_nonneg _) (by decide))
    (mul_le_mul hb hc (abs_nonneg _) (by decide))

theorem bound2 {B : Basis 2} (h : EntriesFit 17 B) : |B.det| ≤ 34359738368 := by
  rw [Matrix.det_fin_two]
  exact minor (entry h _ _) (entry h _ _) (entry h _ _) (entry h _ _)

theorem expansion (B : Basis 3) :
    B.det = B 0 0 * (B 1 1 * B 2 2 - B 1 2 * B 2 1) -
            B 0 1 * (B 1 0 * B 2 2 - B 1 2 * B 2 0) +
            B 0 2 * (B 1 0 * B 2 1 - B 1 1 * B 2 0) := by
  rw [Matrix.det_fin_three]
  ring

theorem bound3 {B : Basis 3} (h : EntriesFit 17 B) : |B.det| ≤ 13510798882111488 := by
  have term (i j k : Fin 3) :
      |B 0 i * (B 1 j * B 2 k - B 1 k * B 2 j)| ≤ 4503599627370496 := by
    rw [abs_mul]
    exact mul_le_mul (entry h 0 i)
      (minor (entry h _ _) (entry h _ _) (entry h _ _) (entry h _ _))
      (abs_nonneg _) (by decide)
  rw [expansion]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (term 0 1 2) (term 1 0 2))) (term 2 0 1))

/-- Shift the signed interval to start at zero. Negative values below the
interval wrap to the high end of the unsigned word, so cannot pass the test. -/
theorem test2 {d : ℤ} (h : |d| ≤ 34359738368) :
    ((BitVec.ofInt 64 d + BitVec.ofInt 64 131072) >>> 18 = 0#64) ↔ Small d 131072 := by
  rw [abs_le] at h
  rw [← BitVec.ofInt_add, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt]
  change ((d + 131072) % 18446744073709551616).toNat / 262144 = 0 ↔ -131072 ≤ d ∧ d < 131072
  omega

theorem test3 {d : ℤ} (h : |d| ≤ 13510798882111488) :
    ((BitVec.ofInt 64 d + BitVec.ofInt 64 262144) >>> 19 = 0#64) ↔ Small d 262144 := by
  rw [abs_le] at h
  rw [← BitVec.ofInt_add, ← BitVec.toNat_inj, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, BitVec.toNat_ofInt]
  change ((d + 262144) % 18446744073709551616).toNat / 524288 = 0 ↔ -262144 ≤ d ∧ d < 262144
  omega

theorem encode_sub (x y : ℤ) :
    BitVec.ofInt 64 (x - y) = BitVec.ofInt 64 x - BitVec.ofInt 64 y := by
  rw [sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

end HermiteSVP.Cramer
