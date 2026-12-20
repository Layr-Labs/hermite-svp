import Submission.BigInt20MulDiv
import Submission.MathSVPEnum

namespace HermiteSVP.LLL12

open Riscv RiscvZkvm.Rv64

-- ============================================================================
-- BitVec Lemmas for Fast 10-Limb Restoring Division `rdiv10_small` (`1246..1344`)
-- ============================================================================

private theorem word_shl3_r {j : Nat} (hj : j < 2 ^ 60) :
    word j <<< (3#6).toNat = word (8 * j) := by
  apply BitVec.eq_of_toNat_eq
  unfold word
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [show 3 % 2 ^ 6 = 3 from rfl, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : j * 2 ^ 3 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 * j < 2 ^ 64)]
  omega

private theorem word_add_one_r (n : Nat) : word n + signExtend12 (1#12) = word (n + 1) := by
  rw [show signExtend12 (1#12) = word 1 from rfl, word_add_nat]

private theorem word_add_neg_one_r {n : Nat} (hn : 1 ≤ n) (hlt : n < 2 ^ 64) :
    word n + signExtend12 (4095#12) = word (n - 1) := by
  have h1 : (signExtend12 (4095#12)).toNat = 2 ^ 64 - 1 := by decide
  apply BitVec.eq_of_toNat_eq
  unfold word
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n - 1 < 2 ^ 64)]
  have hrew : n + (2 ^ 64 - 1) = (n - 1) + 2 ^ 64 := by omega
  rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem slt_word_iff_r {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (word a) (word b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt]
  have h1 : (word a).toInt = (a : Int) := by
    unfold word; rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [show 2 * a < 2 ^ 64 by omega, ↓reduceIte]
  have h2 : (word b).toInt = (b : Int) := by
    unfold word; rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [show 2 * b < 2 ^ 64 by omega, ↓reduceIte]
  rw [h1, h2]; exact Int.ofNat_lt

private theorem slt_word_false_r {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (hge : b ≤ a) :
    BitVec.slt (word a) (word b) = false := by
  rw [Bool.eq_false_iff, ne_eq, slt_word_iff_r ha hb]; omega

private theorem slt_neg_one_zero_r : BitVec.slt (BitVec.ofInt 64 (-1)) (0#64) = true := by decide
private theorem word_zero_add_neg_one_r : word 0 + signExtend12 (4095#12) = BitVec.ofInt 64 (-1) := by decide

private theorem nat_or_eq_add_of_mul_pow (m k r : Nat) (hr : r < 2 ^ k) :
    (m * 2 ^ k) ||| r = m * 2 ^ k + r := by
  induction k generalizing m r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; simp
  | succ k ih =>
    have hdiv : r / 2 < 2 ^ k := by rw [pow_succ'] at hr; omega
    have hrec := ih m (r / 2) hdiv
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      have h1 : (m * 2 ^ (k + 1)) % 2 = 0 := by rw [pow_succ, ← mul_assoc]; exact Nat.mul_mod_left _ 2
      have h2 : (m * 2 ^ (k + 1) + r) % 2 = r % 2 := by
        rw [Nat.add_mod, h1, Nat.zero_add, Nat.mod_mod]
      rw [h1, h2]; simp
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have hd1 : (m * 2 ^ (k + 1)) / 2 = m * 2 ^ k := by rw [pow_succ, ← mul_assoc]; exact Nat.mul_div_cancel _ (by decide)
      have hd2 : (m * 2 ^ (k + 1) + r) / 2 = m * 2 ^ k + r / 2 := by
        rw [pow_succ, ← mul_assoc, mul_comm (m * 2 ^ k) 2, Nat.mul_add_div (by decide)]
      rw [hd1, hd2, ← Nat.testBit_or, hrec]

private theorem bv64_shl1_or (a sc : Word) (hsc : sc.toNat ≤ 1) :
    let lo := (a <<< (1#6).toNat) ||| sc
    let hi := a >>> (63#6).toNat
    lo.toNat + hi.toNat * 2 ^ 64 = 2 * a.toNat + sc.toNat ∧ hi.toNat ≤ 1 := by
  dsimp only
  have ha := BitVec.isLt a
  have h1 : (1#6 : BitVec 6).toNat = 1 := rfl
  have h63 : (63#6 : BitVec 6).toNat = 63 := rfl
  rw [h1, h63, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hdiv : a.toNat / 2 ^ 63 ≤ 1 := by omega
  have hmod : a.toNat * 2 ^ 1 % 2 ^ 64 = (a.toNat % 2 ^ 63) * 2 ^ 1 := by omega
  rw [hmod, nat_or_eq_add_of_mul_pow _ 1 sc.toNat (by omega)]
  omega

private theorem bv64_add_carry_step (x y c : Word) (hc : c.toNat ≤ 1) :
    let t := x + y
    let c1 : Word := if BitVec.ult t x then 1 else 0
    let res := t + c
    let c2 : Word := if BitVec.ult res t then 1 else 0
    let cout := c1 ||| c2
    res.toNat + cout.toNat * 2 ^ 64 = x.toNat + y.toNat + c.toNat ∧ cout.toNat ≤ 1 := by
  dsimp only
  have hx := BitVec.isLt x
  have hy := BitVec.isLt y
  have h1 : (x + y).toNat + (if BitVec.ult (x + y) x then (1 : Word) else 0).toNat * 2 ^ 64 = x.toNat + y.toNat ∧
      (if BitVec.ult (x + y) x then (1 : Word) else 0).toNat ≤ 1 := by
    have hadd := BitVec.toNat_add x y
    by_cases h : BitVec.ult (x + y) x = true
    · simp only [h, ↓reduceIte, show (1 : Word).toNat = 1 from rfl]
      have hlt : (x + y).toNat < x.toNat := by simpa [BitVec.ult] using h
      omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte, show (0 : Word).toNat = 0 from rfl]
      have hge : x.toNat ≤ (x + y).toNat := by
        by_contra hlt; exact h (by simpa [BitVec.ult] using (by omega : (x + y).toNat < x.toNat))
      omega
  have h2 : ((x + y) + c).toNat + (if BitVec.ult ((x + y) + c) (x + y) then (1 : Word) else 0).toNat * 2 ^ 64 =
      (x + y).toNat + c.toNat ∧
      (if BitVec.ult ((x + y) + c) (x + y) then (1 : Word) else 0).toNat ≤ 1 := by
    have hadd := BitVec.toNat_add (x + y) c
    have hxy := BitVec.isLt (x + y)
    by_cases h : BitVec.ult ((x + y) + c) (x + y) = true
    · simp only [h, ↓reduceIte, show (1 : Word).toNat = 1 from rfl]
      have hlt : ((x + y) + c).toNat < (x + y).toNat := by simpa [BitVec.ult] using h
      omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte, show (0 : Word).toNat = 0 from rfl]
      have hge : (x + y).toNat ≤ ((x + y) + c).toNat := by
        by_contra hlt; exact h (by simpa [BitVec.ult] using (by omega : ((x + y) + c).toNat < (x + y).toNat))
      omega
  set c1 : Word := if BitVec.ult (x + y) x then 1 else 0
  set c2 : Word := if BitVec.ult ((x + y) + c) (x + y) then 1 else 0
  have hsum_le : c1.toNat + c2.toNat ≤ 1 := by
    have htot := BitVec.isLt ((x + y) + c)
    omega
  have hor : (c1 ||| c2).toNat = c1.toNat + c2.toNat := by
    have h1le := h1.2; have h2le := h2.2
    clear h1 h2
    generalize c1 = w1 at h1le hsum_le ⊢
    generalize c2 = w2 at h2le hsum_le ⊢
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1le with h0 | h1' <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2le with h0' | h1''
    · rw [BitVec.toNat_or, h0, h0']; decide
    · rw [BitVec.toNat_or, h0, h1'']; decide
    · rw [BitVec.toNat_or, h1', h0']; decide
    · omega
  have h11 : (x + y).toNat + c1.toNat * 2 ^ 64 = x.toNat + y.toNat := h1.1
  have h21 : ((x + y) + c).toNat + c2.toNat * 2 ^ 64 = (x + y).toNat + c.toNat := h2.1
  rw [hor]
  exact ⟨by linarith [h11, h21], hsum_le⟩

private theorem bv64_shl16_or (b c : Word) (hc : c.toNat < 2 ^ 16) :
    let res := (b <<< (16#6).toNat) ||| c
    let cout := b >>> (48#6).toNat
    res.toNat + cout.toNat * 2 ^ 64 = b.toNat * 2 ^ 16 + c.toNat ∧ cout.toNat < 2 ^ 16 := by
  dsimp only
  have hb := BitVec.isLt b
  have h16 : (16#6 : BitVec 6).toNat = 16 := rfl
  have h48 : (48#6 : BitVec 6).toNat = 48 := rfl
  rw [h16, h48, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hmod : b.toNat * 2 ^ 16 % 2 ^ 64 = (b.toNat % 2 ^ 48) * 2 ^ 16 := by omega
  rw [hmod, nat_or_eq_add_of_mul_pow _ 16 c.toNat hc]
  omega

private theorem bv64_xor_allones (x : Word) :
    (x ^^^ signExtend12 (4095#12)).toNat + x.toNat = 2 ^ 64 - 1 := by
  have hx := BitVec.isLt x
  have h1 : signExtend12 (4095#12) = BitVec.allOnes 64 := by decide
  rw [h1, BitVec.xor_allOnes, BitVec.toNat_not]
  omega

private theorem bv64_shr1_or (x : Word) (bit : Nat) (hbit : bit ≤ 1) :
    let cin : Word := if bit = 0 then 0#64 else (1#64 <<< 63)
    let res := (x >>> (1#6).toNat) ||| cin
    let cout := x <<< (63#6).toNat
    2 * res.toNat + x.toNat % 2 = x.toNat + bit * 2 ^ 64 ∧
    cout = (if x.toNat % 2 = 0 then 0#64 else (1#64 <<< 63)) := by
  dsimp only
  have hx := BitVec.isLt x
  have h1 : (1#6 : BitVec 6).toNat = 1 := rfl
  have h63 : (63#6 : BitVec 6).toNat = 63 := rfl
  rw [h1, h63]
  have hcout : x <<< 63 = if x.toNat % 2 = 0 then 0#64 else (1#64 <<< 63) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    by_cases hm : x.toNat % 2 = 0
    · rw [if_pos hm]; change x.toNat * 2 ^ 63 % 2 ^ 64 = 0; omega
    · rw [if_neg hm]; change x.toNat * 2 ^ 63 % 2 ^ 64 = 2 ^ 63; omega
  refine ⟨?_, hcout⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbit with rfl | rfl
  · simp only [↓reduceIte, BitVec.or_zero, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.toNat_or, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hhi : (1#64 <<< 63 : Word).toNat = 1 * 2 ^ 63 := by decide
    rw [hhi, Nat.or_comm, nat_or_eq_add_of_mul_pow 1 63 (x.toNat / 2 ^ 1) (by omega)]
    omega

private theorem bv64_sub_borrow_step (a d b : Word) (hb : b.toNat ≤ 1) :
    let t := a - d
    let b1 : Word := if BitVec.ult a d then 1 else 0
    let res := t - b
    let b2 : Word := if BitVec.ult t b then 1 else 0
    let bout := b1 ||| b2
    res.toNat + d.toNat + b.toNat = a.toNat + bout.toNat * 2 ^ 64 ∧ bout.toNat ≤ 1 := by
  dsimp only
  have ha := BitVec.isLt a
  have hd := BitVec.isLt d
  have h1 : (a - d).toNat + d.toNat = a.toNat + (if BitVec.ult a d then (1 : Word) else 0).toNat * 2 ^ 64 ∧
      (if BitVec.ult a d then (1 : Word) else 0).toNat ≤ 1 := by
    by_cases h : BitVec.ult a d = true
    · simp only [h, ↓reduceIte, show (1 : Word).toNat = 1 from rfl]
      have hlt : a.toNat < d.toNat := by simpa [BitVec.ult] using h
      have hsub : (a - d).toNat = 2 ^ 64 + a.toNat - d.toNat := by rw [BitVec.toNat_sub]; omega
      omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte, show (0 : Word).toNat = 0 from rfl]
      have hge : d.toNat ≤ a.toNat := by
        by_contra hlt; exact h (by simpa [BitVec.ult] using (by omega : a.toNat < d.toNat))
      have hsub : (a - d).toNat = a.toNat - d.toNat := by rw [BitVec.toNat_sub]; omega
      omega
  have h2 : ((a - d) - b).toNat + b.toNat = (a - d).toNat + (if BitVec.ult (a - d) b then (1 : Word) else 0).toNat * 2 ^ 64 ∧
      (if BitVec.ult (a - d) b then (1 : Word) else 0).toNat ≤ 1 := by
    have ht := BitVec.isLt (a - d)
    by_cases h : BitVec.ult (a - d) b = true
    · simp only [h, ↓reduceIte, show (1 : Word).toNat = 1 from rfl]
      have hlt : (a - d).toNat < b.toNat := by simpa [BitVec.ult] using h
      have hsub : ((a - d) - b).toNat = 2 ^ 64 + (a - d).toNat - b.toNat := by rw [BitVec.toNat_sub]; omega
      omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte, show (0 : Word).toNat = 0 from rfl]
      have hge : b.toNat ≤ (a - d).toNat := by
        by_contra hlt; exact h (by simpa [BitVec.ult] using (by omega : (a - d).toNat < b.toNat))
      have hsub : ((a - d) - b).toNat = (a - d).toNat - b.toNat := by rw [BitVec.toNat_sub]; omega
      omega
  set b1 : Word := if BitVec.ult a d then 1 else 0
  set b2 : Word := if BitVec.ult (a - d) b then 1 else 0
  have hsum_le : b1.toNat + b2.toNat ≤ 1 := by
    have hres := BitVec.isLt ((a - d) - b)
    omega
  have hor : (b1 ||| b2).toNat = b1.toNat + b2.toNat := by
    have h1le := h1.2; have h2le := h2.2
    clear h1 h2
    generalize b1 = w1 at h1le hsum_le ⊢
    generalize b2 = w2 at h2le hsum_le ⊢
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1le with h0 | h1' <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2le with h0' | h1''
    · rw [BitVec.toNat_or, h0, h0']; decide
    · rw [BitVec.toNat_or, h0, h1'']; decide
    · rw [BitVec.toNat_or, h1', h0']; decide
    · omega
  rw [hor]
  exact ⟨by have := h1.1; have := h2.1; dsimp only [b1, b2] at *; omega, by omega⟩

private theorem readUN_lt_of_hi_eq_r {n k : Nat} (hk : k < n) {m : Word → Word} {a b : Nat}
    (heq : ∀ j, k < j → j < n → m (word (a + 8 * j)) = m (word (b + 8 * j)))
    (hlt : (m (word (a + 8 * k))).toNat < (m (word (b + 8 * k))).toNat) :
    readUN n m a < readUN n m b := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [readUN_succ, readUN_succ]
    by_cases hkn : k = n
    · subst hkn
      have hlo := readUN_lt k m a
      have h1 : (m (word (a + 8 * k))).toNat * 2 ^ (64 * k) + 2 ^ (64 * k) ≤
          (m (word (b + 8 * k))).toNat * 2 ^ (64 * k) := by
        rw [show (m (word (a + 8 * k))).toNat * 2 ^ (64 * k) + 2 ^ (64 * k) =
          ((m (word (a + 8 * k))).toNat + 1) * 2 ^ (64 * k) by ring]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    · have hklt : k < n := by omega
      have htop : m (word (a + 8 * n)) = m (word (b + 8 * n)) := heq n hklt (Nat.lt_succ_self n)
      have hrec := ih hklt (fun j hj1 hj2 => heq j hj1 (by omega))
      rw [htop]; omega

private theorem word_shl1_r {q : Nat} (hq : q < 2 ^ 60) :
    word q <<< (1#6).toNat = word (2 * q) := by
  apply BitVec.eq_of_toNat_eq
  unfold word
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [show 1 % 2 ^ 6 = 1 from rfl, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : q * 2 ^ 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 * q < 2 ^ 64)]
  omega

private theorem word_even_ori_1 {q : Nat} (hq : q < 2 ^ 60) :
    word (2 * q) ||| signExtend12 (1#12) = word (2 * q + 1) := by
  have h1 : signExtend12 (1#12) = 1#64 := rfl
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  unfold word
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, show (1#64 : Word).toNat = 1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hrew : 2 * q = q * 2 ^ 1 := by ring
  rw [hrew]; exact nat_or_eq_add_of_mul_pow q 1 1 (by decide)

private theorem word_xor_neg_one_ofInt {q : Nat} (hq : q < 2 ^ 60) :
    word q ^^^ signExtend12 (4095#12) = BitVec.ofInt 64 (-(q : Int) - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hnot := bv64_xor_allones (word q)
  have hwq : (word q).toNat = q := by unfold word; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hwq] at hnot
  have hrhs : (BitVec.ofInt 64 (-(q : Int) - 1)).toNat = 2 ^ 64 - 1 - q := by
    rw [BitVec.toNat_ofInt]
    have hmod : (-(q : Int) - 1) % ((2 ^ 64 : Nat) : Int) = ((2 ^ 64 - 1 - q : Nat) : Int) := by omega
    rw [hmod]; exact Int.toNat_natCast _
  rw [hrhs]; omega

private theorem int_ediv_neg_not_trick (N D : Int) (hN : N < 0) (hD : 0 < D) :
    N / D = -(((((-N - 1).toNat / D.toNat : Nat) : Int)) + 1) := by
  set a : Nat := (-N - 1).toNat
  set d : Nat := D.toNat
  have ha : (a : Int) = -N - 1 := Int.toNat_of_nonneg (by omega)
  have hd : (d : Int) = D := Int.toNat_of_nonneg (by omega)
  have hd_pos : 0 < d := by omega
  set q : Nat := a / d
  set r : Nat := a % d
  have hqr : d * q + r = a := Nat.div_add_mod a d
  have hrlt : r < d := Nat.mod_lt a hd_pos
  have hN_eq : N = D * (-(q : Int) - 1) + (D - 1 - (r : Int)) := by
    have hqrI : (d : Int) * (q : Int) + (r : Int) = (a : Int) := by exact_mod_cast hqr
    rw [ha, hd] at hqrI; linarith
  have hrem_lo : 0 ≤ D - 1 - (r : Int) := by omega
  have hrem_hi : D - 1 - (r : Int) < D := by omega
  have hdiv : (D * (-(q : Int) - 1) + (D - 1 - (r : Int))) / D = -(q : Int) - 1 := by
    rw [Int.mul_add_ediv_left _ _ (ne_of_gt hD), Int.ediv_eq_zero_of_lt hrem_lo hrem_hi, add_zero]
  rw [hN_eq, hdiv]; ring

-- ============================================================================
-- 8. rdiv10_small (`1246..1344`)
-- ============================================================================

private theorem readUN_sub_eq_of_agree_hi {n k : Nat} {m1 m2 : Word → Word} {addr : Nat}
    (hk : k ≤ n) (h : ∀ j, k ≤ j → j < n → m1 (word (addr + 8 * j)) = m2 (word (addr + 8 * j))) :
    readUN n m1 addr - readUN k m1 addr = readUN n m2 addr - readUN k m2 addr := by
  induction n with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | succ n ih =>
    by_cases hkn : k = n + 1
    · subst hkn; simp
    · have hle1 : readUN k m1 addr ≤ readUN n m1 addr := by
        unfold readUN; apply Finset.sum_le_sum_of_subset
        intro z hz; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hz; omega)
      have hle2 : readUN k m2 addr ≤ readUN n m2 addr := by
        unfold readUN; apply Finset.sum_le_sum_of_subset
        intro z hz; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hz; omega)
      rw [readUN_succ, readUN_succ, Nat.sub_add_comm hle1, Nat.sub_add_comm hle2,
          ih (by omega) (fun j hj1 hj2 => h j hj1 (by omega)), h n (by omega) (Nat.lt_succ_self n)]

private theorem rdiv10_shr_spec {regions : MemoryRegions} {s0 aSlot tmpSlot retIdx : Nat} {sRef : State}
    (hv : ScratchValid s0 regions)
    (haS : aSlot < NUM_SLOTS) (htmp : tmpSlot < NUM_SLOTS) (hne_at : aSlot ≠ tmpSlot) :
    ∀ (D' : Nat) {sC : State},
    sC.pc = pcAt 1196 → sC.getReg .x1 = pcAt retIdx →
    sC.getReg .x10 = word (slotAddr s0 aSlot) →
    sC.getReg .x12 = word (slotAddr s0 tmpSlot) →
    readUN 10 sC.getMem (slotAddr s0 tmpSlot) = 2 * D' →
    LeafRegsPreserved sRef sC →     ∃ sS, BoundedRuns regions RiscvArtifact.image sC sS 105 105 ∧
      sS.pc = pcAt 1208 ∧ sS.getReg .x1 = pcAt retIdx ∧
      sS.getReg .x10 = word (slotAddr s0 aSlot) ∧
      sS.getReg .x12 = word (slotAddr s0 tmpSlot) ∧
      sS.getReg .x15 = sC.getReg .x15 ∧ sS.getReg .x16 = sC.getReg .x16 ∧ sS.getReg .x17 = sC.getReg .x17 ∧
      LeafRegsPreserved sRef sS ∧ MemOnlySlot s0 tmpSlot sC sS ∧
      readUN 10 sS.getMem (slotAddr s0 tmpSlot) = D' := by
  intro D' sC hpcC hraC ha0C ha2C hD_even hregC
  obtain ⟨ss1, rs1, hpcs1, hus1⟩ := exec_addi (regions := regions) hpcC (by decide) dec_1196
  obtain ⟨ss2, rs2, hpcs2, hus2⟩ := exec_addi (regions := regions) hpcs1 (by decide) dec_1197
  have hlpShr : ∀ (rem : Nat) {sK : State} (bit : Nat), rem ≤ 10 → bit ≤ 1 →
      sK.pc = pcAt 1198 → sK.getReg .x1 = pcAt retIdx →
      sK.getReg .x10 = word (slotAddr s0 aSlot) →
      sK.getReg .x12 = word (slotAddr s0 tmpSlot) →
      sK.getReg .x15 = sC.getReg .x15 → sK.getReg .x16 = sC.getReg .x16 → sK.getReg .x17 = sC.getReg .x17 →
      sK.getReg .x5 = (if rem = 0 then BitVec.ofInt 64 (-1) else word (rem - 1)) →
      sK.getReg .x6 = (if bit = 0 then 0#64 else (1#64 <<< 63)) →
      LeafRegsPreserved sRef sK → MemOnlySlot s0 tmpSlot sC sK →
      (∀ j < rem, sK.getMem (word (slotAddr s0 tmpSlot + 8 * j)) =
        sC.getMem (word (slotAddr s0 tmpSlot + 8 * j))) →
      2 * (readUN 10 sK.getMem (slotAddr s0 tmpSlot) - readUN rem sK.getMem (slotAddr s0 tmpSlot)) +
        bit * 2 ^ (64 * rem) =
        readUN 10 sC.getMem (slotAddr s0 tmpSlot) - readUN rem sC.getMem (slotAddr s0 tmpSlot) →
      ∃ sS, BoundedRuns regions RiscvArtifact.image sK sS (10 * rem + 1) (10 * rem + 1) ∧
        sS.pc = pcAt 1208 ∧ sS.getReg .x1 = pcAt retIdx ∧
        sS.getReg .x10 = word (slotAddr s0 aSlot) ∧
        sS.getReg .x12 = word (slotAddr s0 tmpSlot) ∧
        sS.getReg .x15 = sC.getReg .x15 ∧ sS.getReg .x16 = sC.getReg .x16 ∧ sS.getReg .x17 = sC.getReg .x17 ∧
        LeafRegsPreserved sRef sS ∧ MemOnlySlot s0 tmpSlot sC sS ∧
        ∃ b : Nat, b ≤ 1 ∧ 2 * readUN 10 sS.getMem (slotAddr s0 tmpSlot) + b =
          readUN 10 sC.getMem (slotAddr s0 tmpSlot) := by
    intro rem
    induction rem with
    | zero =>
      intro sK bit _ hbit hpcK hraK ha0K ha2K hx15K hx16K hx17K hx5K hx6K hregK hmemK _ hinvK
      obtain ⟨sd, rd, hpcd, hrgd, hmed⟩ := exec_blt (regions := regions) (tgtIdx := 1208) hpcK (by decide) dec_1198 (by decide)
      have hlt : BitVec.slt (sK.getReg .x5) (sK.getReg .x0) = true := by
        rw [hx5K, if_pos rfl, show sK.getReg .x0 = 0#64 from rfl]; exact slt_neg_one_zero_r
      rw [if_pos hlt] at hpcd
      rw [readUN_zero, readUN_zero, Nat.sub_zero, Nat.sub_zero, Nat.mul_zero, pow_zero, mul_one] at hinvK
      exact ⟨sd, rd.mono (by omega) (by omega), hpcd, (hrgd .x1).trans hraK,
        (hrgd .x10).trans ha0K, (hrgd .x12).trans ha2K,
        (hrgd .x15).trans hx15K, (hrgd .x16).trans hx16K, (hrgd .x17).trans hx17K,
        hregK.of_regEq hrgd, hmemK.of_memEq hmed, bit, hbit,
        by rw [readUN_congr (fun _ _ => hmed _)]; exact hinvK⟩
    | succ i ih =>
      intro sK bit hi10 hbit hpcK hraK ha0K ha2K hx15K hx16K hx17K hx5K hx6K hregK hmemK hloUn hinvK
      have hi_lt : i < 10 := by omega
      have hi_L : i < LIMBS := by unfold LIMBS; omega
      have hx5_i : sK.getReg .x5 = word i := by simpa using hx5K
      obtain ⟨sd1, rd1, hpcd1, hrgd1, hmed1⟩ := exec_blt (regions := regions) (tgtIdx := 1208) hpcK (by decide) dec_1198 (by decide)
      have hnotlt : BitVec.slt (sK.getReg .x5) (sK.getReg .x0) = false := by
        rw [hx5_i, show sK.getReg .x0 = word 0 from rfl]; exact slt_word_false_r (by omega) (by omega) (Nat.zero_le _)
      rw [if_neg (by rw [hnotlt]; decide)] at hpcd1
      obtain ⟨sd2, rd2, hpcd2, hud2⟩ := exec_slli (regions := regions) hpcd1 (by decide) dec_1199
      obtain ⟨sd3, rd3, hpcd3, hud3⟩ := exec_add (regions := regions) hpcd2 (by decide) dec_1200
      have htmpA : sd3.getReg .x7 + signExtend12 (0#12) = word (slotAddr s0 tmpSlot + 8 * i) := by
        rw [add_sext_zero, hud3.get_eq (by decide), hud2.get_ne (by decide), hrgd1 .x12, ha2K,
            hud2.get_eq (by decide), hrgd1 .x5, hx5_i, word_shl3_r (by omega), word_add_nat]
      obtain ⟨sd4, rd4, hpcd4, hud4⟩ := exec_ld hpcd3 (by decide) dec_1201 htmpA
        (hv.limb_inMem htmp hi_L) (hv.limb_aligned _ _) (hv.perm tmpSlot htmp i hi_L).1
      obtain ⟨sd5, rd5, hpcd5, hud5⟩ := exec_srli (regions := regions) hpcd4 (by decide) dec_1202
      obtain ⟨sd6, rd6, hpcd6, hud6⟩ := exec_or (regions := regions) hpcd5 (by decide) dec_1203
      obtain ⟨sd7, rd7, hpcd7, hud7⟩ := exec_slli (regions := regions) hpcd6 (by decide) dec_1204
      have htmpA7 : sd7.getReg .x7 + signExtend12 (0#12) = word (slotAddr s0 tmpSlot + 8 * i) := by
        rw [hud7.get_ne (by decide), hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide)]; exact htmpA
      obtain ⟨sd8, rd8, hpcd8, hrgd8, hsdd8⟩ := exec_sd hpcd7 (by decide) dec_1205 htmpA7
        (hv.limb_inMem htmp hi_L) (hv.limb_aligned _ _) (hv.perm tmpSlot htmp i hi_L).2
      obtain ⟨sd9, rd9, hpcd9, hud9⟩ := exec_addi (regions := regions) hpcd8 (by decide) dec_1206
      obtain ⟨sd10, rd10, hpcd10, hud10⟩ := exec_jal (regions := regions) (tgtIdx := 1198) hpcd9 (by decide) dec_1207 (by decide)
      have rstep := rd1.thenDo rd2 |>.thenDo rd3 |>.thenDo rd4 |>.thenDo rd5 |>.thenDo rd6 |>.thenDo rd7 |>.thenDo rd8 |>.thenDo rd9 |>.thenDo rd10
      have hmem7_K : ∀ a, sd7.getMem a = sK.getMem a := fun a => by rw [hud7.2, hud6.2, hud5.2, hud4.2, hud3.2, hud2.2, hmed1]
      have hmem10 : MemOnlySlot s0 tmpSlot sC sd10 :=
        (((hmemK.of_memEq hmem7_K).of_sd hi_L hsdd8).of_memEq hud9.2).of_memEq hud10.2
      have hreg10 : LeafRegsPreserved sRef sd10 :=
        (((((((((hregK.of_regEq hrgd1).of_regUpdate hud2 rfl).of_regUpdate hud3 rfl).of_regUpdate hud4 rfl).of_regUpdate hud5 rfl).of_regUpdate hud6 rfl).of_regUpdate hud7 rfl).of_regEq hrgd8).of_regUpdate hud9 rfl).of_regUpdate hud10 rfl
      set x := sC.getMem (word (slotAddr s0 tmpSlot + 8 * i))
      have hx_eq : sd4.getReg .x28 = x := by
        rw [hud4.get_eq (by decide), hud3.2, hud2.2, hmed1]; exact hloUn i (Nat.lt_succ_self i)
      have hres : sd7.getReg .x29 = (x >>> (1#6).toNat) ||| (if bit = 0 then 0#64 else (1#64 <<< 63)) := by
        rw [hud7.get_ne (by decide), hud6.get_eq (by decide), hud5.get_eq (by decide), hx_eq,
            hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x6, hx6K]
      have hcout : sd10.getReg .x6 = x <<< (63#6).toNat := by
        rw [hud10.get_ne (by decide), hud9.get_ne (by decide), hrgd8 .x6, hud7.get_eq (by decide),
            hud6.get_ne (by decide), hud5.get_ne (by decide), hx_eq]
      have ⟨hsh_eq, hcout_eq⟩ := bv64_shr1_or x bit hbit
      have hinv10 : 2 * (readUN 10 sd10.getMem (slotAddr s0 tmpSlot) - readUN i sd10.getMem (slotAddr s0 tmpSlot)) +
          (x.toNat % 2) * 2 ^ (64 * i) =
          readUN 10 sC.getMem (slotAddr s0 tmpSlot) - readUN i sC.getMem (slotAddr s0 tmpSlot) := by
        have hlo10 : readUN i sd10.getMem (slotAddr s0 tmpSlot) = readUN i sK.getMem (slotAddr s0 tmpSlot) := by
          apply readUN_congr; intro j hj
          rw [hud10.2, hud9.2, hsdd8, if_neg (slot_addr_ne hv.inMem htmp htmp (by omega) hi_L (Or.inr (by omega))), hmem7_K]
        have hlo_eq : readUN i sK.getMem (slotAddr s0 tmpSlot) = readUN i sC.getMem (slotAddr s0 tmpSlot) :=
          readUN_congr (fun j hj => hloUn j (by omega))
        have hhi10 : readUN 10 sd10.getMem (slotAddr s0 tmpSlot) - readUN (i + 1) sd10.getMem (slotAddr s0 tmpSlot) =
            readUN 10 sK.getMem (slotAddr s0 tmpSlot) - readUN (i + 1) sK.getMem (slotAddr s0 tmpSlot) := by
          apply readUN_sub_eq_of_agree_hi (by omega)
          intro j hj1 hj2
          rw [hud10.2, hud9.2, hsdd8,
              if_neg (slot_addr_ne hv.inMem htmp htmp (by unfold LIMBS; omega) hi_L (Or.inr (by omega))), hmem7_K]
        have hcur10 : sd10.getMem (word (slotAddr s0 tmpSlot + 8 * i)) = (x >>> (1#6).toNat) ||| (if bit = 0 then 0#64 else (1#64 <<< 63)) := by
          rw [hud10.2, hud9.2, hsdd8, if_pos rfl, hres]
        have hle1 : readUN (i + 1) sd10.getMem (slotAddr s0 tmpSlot) ≤ readUN 10 sd10.getMem (slotAddr s0 tmpSlot) := by
          unfold readUN; apply Finset.sum_le_sum_of_subset
          intro z hz; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hz; omega)
        have hle2 : readUN (i + 1) sC.getMem (slotAddr s0 tmpSlot) ≤ readUN 10 sC.getMem (slotAddr s0 tmpSlot) := by
          unfold readUN; apply Finset.sum_le_sum_of_subset
          intro z hz; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hz; omega)
        have hle3 : readUN (i + 1) sK.getMem (slotAddr s0 tmpSlot) ≤ readUN 10 sK.getMem (slotAddr s0 tmpSlot) := by
          unfold readUN; apply Finset.sum_le_sum_of_subset
          intro z hz; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hz; omega)
        have hpow : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
          rw [show 64 * (i + 1) = 64 + 64 * i by omega, pow_add]
        set P : Nat := 2 ^ (64 * i)
        set resW : Nat := ((x >>> (1#6).toNat) ||| (if bit = 0 then 0#64 else (1#64 <<< 63))).toNat
        have hhi_eq : readUN 10 sd10.getMem (slotAddr s0 tmpSlot) - readUN i sd10.getMem (slotAddr s0 tmpSlot) =
            (readUN 10 sK.getMem (slotAddr s0 tmpSlot) - readUN (i + 1) sK.getMem (slotAddr s0 tmpSlot)) +
            resW * P := by
          have hs1 := readUN_succ i sd10.getMem (slotAddr s0 tmpSlot)
          rw [hcur10] at hs1
          have : readUN 10 sd10.getMem (slotAddr s0 tmpSlot) =
              (readUN 10 sd10.getMem (slotAddr s0 tmpSlot) - readUN (i + 1) sd10.getMem (slotAddr s0 tmpSlot)) +
              readUN (i + 1) sd10.getMem (slotAddr s0 tmpSlot) := (Nat.sub_add_cancel hle1).symm
          rw [hhi10, hs1] at this
          have hle_i : readUN i sd10.getMem (slotAddr s0 tmpSlot) ≤ readUN 10 sd10.getMem (slotAddr s0 tmpSlot) := by
            omega
          have : readUN 10 sd10.getMem (slotAddr s0 tmpSlot) - readUN i sd10.getMem (slotAddr s0 tmpSlot) =
              (readUN 10 sK.getMem (slotAddr s0 tmpSlot) - readUN (i + 1) sK.getMem (slotAddr s0 tmpSlot)) +
              resW * P := by
            have := Nat.sub_add_cancel hle_i
            dsimp only [resW, P] at this ⊢
            omega
          exact this
        have hC_eq : readUN 10 sC.getMem (slotAddr s0 tmpSlot) - readUN i sC.getMem (slotAddr s0 tmpSlot) =
            (readUN 10 sC.getMem (slotAddr s0 tmpSlot) - readUN (i + 1) sC.getMem (slotAddr s0 tmpSlot)) +
            x.toNat * P := by
          have hs2 := readUN_succ i sC.getMem (slotAddr s0 tmpSlot)
          have : readUN 10 sC.getMem (slotAddr s0 tmpSlot) =
              (readUN 10 sC.getMem (slotAddr s0 tmpSlot) - readUN (i + 1) sC.getMem (slotAddr s0 tmpSlot)) +
              readUN (i + 1) sC.getMem (slotAddr s0 tmpSlot) := (Nat.sub_add_cancel hle2).symm
          rw [hs2] at this
          have hle_i : readUN i sC.getMem (slotAddr s0 tmpSlot) ≤ readUN 10 sC.getMem (slotAddr s0 tmpSlot) := by
            omega
          have := Nat.sub_add_cancel hle_i
          dsimp only [x, P] at this ⊢
          omega
        rw [hhi_eq, hC_eq]
        have hinvK' : 2 * (readUN 10 sK.getMem (slotAddr s0 tmpSlot) - readUN (i + 1) sK.getMem (slotAddr s0 tmpSlot)) +
            bit * 2 ^ 64 * P =
            readUN 10 sC.getMem (slotAddr s0 tmpSlot) - readUN (i + 1) sC.getMem (slotAddr s0 tmpSlot) := by
          rw [hpow, ← mul_assoc] at hinvK; exact hinvK
        have hstep_mul : 2 * (resW * P) + (x.toNat % 2) * P = x.toNat * P + bit * 2 ^ 64 * P := by
          calc 2 * (resW * P) + (x.toNat % 2) * P
              = (2 * resW + x.toNat % 2) * P := by ring
            _ = (x.toNat + bit * 2 ^ 64) * P := by rw [hsh_eq]
            _ = x.toNat * P + bit * 2 ^ 64 * P := by ring
        linarith [hinvK', hstep_mul]
      have hx5_10 : sd10.getReg .x5 = (if i = 0 then BitVec.ofInt 64 (-1) else word (i - 1)) := by
        rw [hud10.get_ne (by decide), hud9.get_eq (by decide), hrgd8 .x5, hud7.get_ne (by decide), hud6.get_ne (by decide),
            hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x5, hx5_i]
        by_cases hi0 : i = 0
        · subst hi0; rw [if_pos rfl]; exact word_zero_add_neg_one_r
        · rw [if_neg hi0]; exact word_add_neg_one_r (by omega) (by omega)
      obtain ⟨sS, rrest, hpcS, hraS, ha0S, ha2S, hx15S, hx16S, hx17S, hregS, hmemS, hdoneS⟩ :=
        ih (x.toNat % 2) (by omega) (by omega) hpcd10
          (by rw [hud10.get_ne (by decide), hud9.get_ne (by decide), hrgd8 .x1, hud7.get_ne (by decide), hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x1, hraK])
          (by rw [hud10.get_ne (by decide), hud9.get_ne (by decide), hrgd8 .x10, hud7.get_ne (by decide), hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x10, ha0K])
          (by rw [hud10.get_ne (by decide), hud9.get_ne (by decide), hrgd8 .x12, hud7.get_ne (by decide), hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x12, ha2K])
          (by rw [hud10.get_ne (by decide), hud9.get_ne (by decide), hrgd8 .x15, hud7.get_ne (by decide), hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x15, hx15K])
          (by rw [hud10.get_ne (by decide), hud9.get_ne (by decide), hrgd8 .x16, hud7.get_ne (by decide), hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x16, hx16K])
          (by rw [hud10.get_ne (by decide), hud9.get_ne (by decide), hrgd8 .x17, hud7.get_ne (by decide), hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x17, hx17K])
          hx5_10 (by rw [hcout, hcout_eq]) hreg10 hmem10
          (fun j hj => by
            rw [hud10.2, hud9.2, hsdd8, if_neg (slot_addr_ne hv.inMem htmp htmp (by unfold LIMBS; omega) hi_L (Or.inr (by omega))), hmem7_K]
            exact hloUn j (by omega))
          hinv10
      exact ⟨sS, (rstep.thenDo rrest).mono (by omega) (by omega), hpcS, hraS, ha0S, ha2S, hx15S, hx16S, hx17S, hregS, hmemS, hdoneS⟩
  have hmem2 : ∀ a, ss2.getMem a = sC.getMem a := fun a => by rw [hus2.2, hus1.2]
  obtain ⟨sS, rlp, hpcS, hraS, ha0S, ha2S, hx15S, hx16S, hx17S, hregS, hmemS, b, hb1, hbEq⟩ :=
    hlpShr 10 0 le_rfl (by omega) hpcs2
      (by rw [hus2.get_ne (by decide), hus1.get_ne (by decide), hraC])
      (by rw [hus2.get_ne (by decide), hus1.get_ne (by decide), ha0C])
      (by rw [hus2.get_ne (by decide), hus1.get_ne (by decide), ha2C])
      (by rw [hus2.get_ne (by decide), hus1.get_ne (by decide)])
      (by rw [hus2.get_ne (by decide), hus1.get_ne (by decide)])
      (by rw [hus2.get_ne (by decide), hus1.get_ne (by decide)])
      (by rw [hus2.get_ne (by decide), hus1.get_eq (by decide), show sC.getReg .x0 = 0#64 from rfl]; rfl)
      (by rw [hus2.get_eq (by decide), show ss1.getReg .x0 = 0#64 from rfl]; rfl)
      ((hregC.of_regUpdate hus1 rfl).of_regUpdate hus2 rfl)
      (MemOnlySlot.of_memEq (fun _ _ => rfl) hmem2)
      (fun j _ => hmem2 _)
      (by rw [Nat.sub_self, Nat.sub_self]; simp)
  rw [hD_even] at hbEq
  exact ⟨sS, (rs1.thenDo rs2 |>.thenDo rlp).mono (by omega) (by omega), hpcS, hraS, ha0S, ha2S,
    hx15S, hx16S, hx17S, hregS, hmemS, by omega⟩

private theorem rdiv10_cmp_spec {regions : MemoryRegions} {s0 aSlot tmpSlot retIdx : Nat} {sRef : State}
    (hv : ScratchValid s0 regions)
    (haS : aSlot < NUM_SLOTS) (htmp : tmpSlot < NUM_SLOTS) (hne_at : aSlot ≠ tmpSlot) :
    ∀ {sC : State},
    sC.pc = pcAt 1209 → sC.getReg .x1 = pcAt retIdx →
    sC.getReg .x10 = word (slotAddr s0 aSlot) →
    sC.getReg .x12 = word (slotAddr s0 tmpSlot) →
    LeafRegsPreserved sRef sC →
    ∃ sM, BoundedRuns regions RiscvArtifact.image sC sM 105 105 ∧
      sM.pc = (if readUN 10 sC.getMem (slotAddr s0 aSlot) < readUN 10 sC.getMem (slotAddr s0 tmpSlot)
        then pcAt 1238 else pcAt 1220) ∧
      sM.getReg .x1 = pcAt retIdx ∧
      sM.getReg .x10 = word (slotAddr s0 aSlot) ∧
      sM.getReg .x12 = word (slotAddr s0 tmpSlot) ∧
      sM.getReg .x15 = sC.getReg .x15 ∧ sM.getReg .x16 = sC.getReg .x16 ∧ sM.getReg .x17 = sC.getReg .x17 ∧
      LeafRegsPreserved sRef sM ∧ (∀ a, sM.getMem a = sC.getMem a) := by
  intro sC hpcC hraC ha0C ha2C hregC
  obtain ⟨sm0, rm0, hpcm0, hum0⟩ := exec_addi (regions := regions) hpcC (by decide) dec_1209
  have hlpCmp : ∀ (rem : Nat) {sK : State}, rem ≤ 10 →
      sK.pc = pcAt 1210 → sK.getReg .x1 = pcAt retIdx →
      sK.getReg .x10 = word (slotAddr s0 aSlot) →
      sK.getReg .x12 = word (slotAddr s0 tmpSlot) →
      sK.getReg .x15 = sC.getReg .x15 → sK.getReg .x16 = sC.getReg .x16 → sK.getReg .x17 = sC.getReg .x17 →
      sK.getReg .x5 = (if rem = 0 then BitVec.ofInt 64 (-1) else word (rem - 1)) →
      LeafRegsPreserved sRef sK → (∀ a, sK.getMem a = sC.getMem a) →
      (∀ j, rem ≤ j → j < 10 →
        sC.getMem (word (slotAddr s0 aSlot + 8 * j)) = sC.getMem (word (slotAddr s0 tmpSlot + 8 * j))) →
      ∃ sM, BoundedRuns regions RiscvArtifact.image sK sM (10 * rem + 1) (10 * rem + 1) ∧
        sM.pc = (if readUN 10 sC.getMem (slotAddr s0 aSlot) < readUN 10 sC.getMem (slotAddr s0 tmpSlot)
          then pcAt 1238 else pcAt 1220) ∧
        sM.getReg .x1 = pcAt retIdx ∧
        sM.getReg .x10 = word (slotAddr s0 aSlot) ∧
        sM.getReg .x12 = word (slotAddr s0 tmpSlot) ∧
        sM.getReg .x15 = sC.getReg .x15 ∧ sM.getReg .x16 = sC.getReg .x16 ∧ sM.getReg .x17 = sC.getReg .x17 ∧
        LeafRegsPreserved sRef sM ∧ (∀ a, sM.getMem a = sC.getMem a) := by
    intro rem
    induction rem with
    | zero =>
      intro sK _ hpcK hraK ha0K ha2K hx15K hx16K hx17K hx5K hregK hmemK heqK
      obtain ⟨sd, rd, hpcd, hrgd, hmed⟩ := exec_blt (regions := regions) (tgtIdx := 1220) hpcK (by decide) dec_1210 (by decide)
      have hlt : BitVec.slt (sK.getReg .x5) (sK.getReg .x0) = true := by
        rw [hx5K, if_pos rfl, show sK.getReg .x0 = 0#64 from rfl]; exact slt_neg_one_zero_r
      rw [if_pos hlt] at hpcd
      have hUeq : readUN 10 sC.getMem (slotAddr s0 aSlot) = readUN 10 sC.getMem (slotAddr s0 tmpSlot) := by
        unfold readUN; apply Finset.sum_congr rfl; intro j hj; rw [heqK j (Nat.zero_le _) (Finset.mem_range.mp hj)]
      rw [hUeq, if_neg (Nat.lt_irrefl _)]
      exact ⟨sd, rd.mono (by omega) (by omega), hpcd, (hrgd .x1).trans hraK,
        (hrgd .x10).trans ha0K, (hrgd .x12).trans ha2K,
        (hrgd .x15).trans hx15K, (hrgd .x16).trans hx16K, (hrgd .x17).trans hx17K,
        hregK.of_regEq hrgd, fun a => by rw [hmed, hmemK]⟩
    | succ i ih =>
      intro sK hi10 hpcK hraK ha0K ha2K hx15K hx16K hx17K hx5K hregK hmemK heqK
      have hi_lt : i < 10 := by omega
      have hi_L : i < LIMBS := by unfold LIMBS; omega
      have hx5_i : sK.getReg .x5 = word i := by simpa using hx5K
      obtain ⟨sd1, rd1, hpcd1, hrgd1, hmed1⟩ := exec_blt (regions := regions) (tgtIdx := 1220) hpcK (by decide) dec_1210 (by decide)
      have hnotlt : BitVec.slt (sK.getReg .x5) (sK.getReg .x0) = false := by
        rw [hx5_i, show sK.getReg .x0 = word 0 from rfl]; exact slt_word_false_r (by omega) (by omega) (Nat.zero_le _)
      rw [if_neg (by rw [hnotlt]; decide)] at hpcd1
      obtain ⟨sd2, rd2, hpcd2, hud2⟩ := exec_slli (regions := regions) hpcd1 (by decide) dec_1211
      obtain ⟨sd3, rd3, hpcd3, hud3⟩ := exec_add (regions := regions) hpcd2 (by decide) dec_1212
      have haA : sd3.getReg .x7 + signExtend12 (0#12) = word (slotAddr s0 aSlot + 8 * i) := by
        rw [add_sext_zero, hud3.get_eq (by decide), hud2.get_ne (by decide), hrgd1 .x10, ha0K,
            hud2.get_eq (by decide), hrgd1 .x5, hx5_i, word_shl3_r (by omega), word_add_nat]
      obtain ⟨sd4, rd4, hpcd4, hud4⟩ := exec_ld hpcd3 (by decide) dec_1213 haA
        (hv.limb_inMem haS hi_L) (hv.limb_aligned _ _) (hv.perm aSlot haS i hi_L).1
      obtain ⟨sd5, rd5, hpcd5, hud5⟩ := exec_add (regions := regions) hpcd4 (by decide) dec_1214
      have htmpA : sd5.getReg .x7 + signExtend12 (0#12) = word (slotAddr s0 tmpSlot + 8 * i) := by
        rw [add_sext_zero, hud5.get_eq (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide),
            hud2.get_ne (by decide), hrgd1 .x12, ha2K, hud4.get_ne (by decide), hud3.get_ne (by decide),
            hud2.get_eq (by decide), hrgd1 .x5, hx5_i, word_shl3_r (by omega), word_add_nat]
      obtain ⟨sd6, rd6, hpcd6, hud6⟩ := exec_ld hpcd5 (by decide) dec_1215 htmpA
        (hv.limb_inMem htmp hi_L) (hv.limb_aligned _ _) (hv.perm tmpSlot htmp i hi_L).1
      obtain ⟨sd7, rd7, hpcd7, hrgd7, hmed7⟩ := exec_bltu (regions := regions) (tgtIdx := 1238) hpcd6 (by decide) dec_1216 (by decide)
      have hmem7 : ∀ a, sd7.getMem a = sC.getMem a := fun a => by rw [hmed7, hud6.2, hud5.2, hud4.2, hud3.2, hud2.2, hmed1, hmemK]
      have hreg7 : LeafRegsPreserved sRef sd7 :=
        ((((((hregK.of_regEq hrgd1).of_regUpdate hud2 rfl).of_regUpdate hud3 rfl).of_regUpdate hud4 rfl).of_regUpdate hud5 rfl).of_regUpdate hud6 rfl).of_regEq hrgd7
      set wa := sC.getMem (word (slotAddr s0 aSlot + 8 * i))
      set wd := sC.getMem (word (slotAddr s0 tmpSlot + 8 * i))
      have hwa : sd6.getReg .x28 = wa := by rw [hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_eq (by decide), hud3.2, hud2.2, hmed1, hmemK]
      have hwd : sd6.getReg .x29 = wd := by rw [hud6.get_eq (by decide), hud5.2, hud4.2, hud3.2, hud2.2, hmed1, hmemK]
      by_cases had : wa.toNat < wd.toNat
      · rw [if_pos (by rw [hwa, hwd]; simpa [BitVec.ult] using had)] at hpcd7
        have hUlt := readUN_lt_of_hi_eq_r hi_lt (fun j hj1 hj2 => heqK j (by omega) hj2) had
        rw [if_pos hUlt]
        exact ⟨sd7, (rd1.thenDo rd2 |>.thenDo rd3 |>.thenDo rd4 |>.thenDo rd5 |>.thenDo rd6 |>.thenDo rd7).mono (by omega) (by omega),
          hpcd7,
          by rw [hrgd7 .x1, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x1, hraK],
          by rw [hrgd7 .x10, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x10, ha0K],
          by rw [hrgd7 .x12, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x12, ha2K],
          by rw [hrgd7 .x15, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x15, hx15K],
          by rw [hrgd7 .x16, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x16, hx16K],
          by rw [hrgd7 .x17, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x17, hx17K],
          hreg7, hmem7⟩
      · rw [if_neg (by rw [hwa, hwd]; simp [BitVec.ult]; omega)] at hpcd7
        obtain ⟨sd8, rd8, hpcd8, hrgd8, hmed8⟩ := exec_bltu (regions := regions) (tgtIdx := 1220) hpcd7 (by decide) dec_1217 (by decide)
        have hmem8 : ∀ a, sd8.getMem a = sC.getMem a := fun a => by rw [hmed8, hmem7]
        have hreg8 : LeafRegsPreserved sRef sd8 := hreg7.of_regEq hrgd8
        by_cases hda : wd.toNat < wa.toNat
        · rw [if_pos (by rw [hrgd7 .x29, hwd, hrgd7 .x28, hwa]; simpa [BitVec.ult] using hda)] at hpcd8
          have hUgt := readUN_lt_of_hi_eq_r hi_lt (fun j hj1 hj2 => (heqK j (by omega) hj2).symm) hda
          rw [if_neg (by omega)]
          exact ⟨sd8, (rd1.thenDo rd2 |>.thenDo rd3 |>.thenDo rd4 |>.thenDo rd5 |>.thenDo rd6 |>.thenDo rd7 |>.thenDo rd8).mono (by omega) (by omega),
            hpcd8,
            by rw [hrgd8 .x1, hrgd7 .x1, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x1, hraK],
            by rw [hrgd8 .x10, hrgd7 .x10, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x10, ha0K],
            by rw [hrgd8 .x12, hrgd7 .x12, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x12, ha2K],
            by rw [hrgd8 .x15, hrgd7 .x15, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x15, hx15K],
            by rw [hrgd8 .x16, hrgd7 .x16, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x16, hx16K],
            by rw [hrgd8 .x17, hrgd7 .x17, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x17, hx17K],
            hreg8, hmem8⟩
        · rw [if_neg (by rw [hrgd7 .x29, hwd, hrgd7 .x28, hwa]; simp [BitVec.ult]; omega)] at hpcd8
          have hw_eq : wa = wd := BitVec.eq_of_toNat_eq (by omega)
          obtain ⟨sd9, rd9, hpcd9, hud9⟩ := exec_addi (regions := regions) hpcd8 (by decide) dec_1218
          obtain ⟨sd10, rd10, hpcd10, hud10⟩ := exec_jal (regions := regions) (tgtIdx := 1210) hpcd9 (by decide) dec_1219 (by decide)
          have hx5_10 : sd10.getReg .x5 = (if i = 0 then BitVec.ofInt 64 (-1) else word (i - 1)) := by
            rw [hud10.get_ne (by decide), hud9.get_eq (by decide), hrgd8 .x5, hrgd7 .x5,
                hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide),
                hud2.get_ne (by decide), hrgd1 .x5, hx5_i]
            by_cases hi0 : i = 0
            · subst hi0; rw [if_pos rfl]; exact word_zero_add_neg_one_r
            · rw [if_neg hi0]; exact word_add_neg_one_r (by omega) (by omega)
          obtain ⟨sM, rrest, hpcM, hraM, ha0M, ha2M, hx15M, hx16M, hx17M, hregM, hmemM⟩ :=
            ih (by omega) hpcd10
              (by rw [hud10.get_ne (by decide), hud9.get_ne (by decide), hrgd8 .x1, hrgd7 .x1, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x1, hraK])
              (by rw [hud10.get_ne (by decide), hud9.get_ne (by decide), hrgd8 .x10, hrgd7 .x10, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x10, ha0K])
              (by rw [hud10.get_ne (by decide), hud9.get_ne (by decide), hrgd8 .x12, hrgd7 .x12, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x12, ha2K])
              (by rw [hud10.get_ne (by decide), hud9.get_ne (by decide), hrgd8 .x15, hrgd7 .x15, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x15, hx15K])
              (by rw [hud10.get_ne (by decide), hud9.get_ne (by decide), hrgd8 .x16, hrgd7 .x16, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x16, hx16K])
              (by rw [hud10.get_ne (by decide), hud9.get_ne (by decide), hrgd8 .x17, hrgd7 .x17, hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x17, hx17K])
              hx5_10 ((hreg8.of_regUpdate hud9 rfl).of_regUpdate hud10 rfl)
              (fun a => by rw [hud10.2, hud9.2, hmem8])
              (fun j hj1 hj2 => if heq : j = i then heq ▸ hw_eq else heqK j (by omega) hj2)
          have rstep := rd1.thenDo rd2 |>.thenDo rd3 |>.thenDo rd4 |>.thenDo rd5 |>.thenDo rd6 |>.thenDo rd7 |>.thenDo rd8 |>.thenDo rd9 |>.thenDo rd10
          exact ⟨sM, (rstep.thenDo rrest).mono (by omega) (by omega), hpcM, hraM, ha0M, ha2M, hx15M, hx16M, hx17M, hregM, hmemM⟩
  obtain ⟨sM, rlp, hpcM, hraM, ha0M, ha2M, hx15M, hx16M, hx17M, hregM, hmemM⟩ :=
    hlpCmp 10 le_rfl hpcm0
      (by rw [hum0.get_ne (by decide), hraC]) (by rw [hum0.get_ne (by decide), ha0C]) (by rw [hum0.get_ne (by decide), ha2C])
      (by rw [hum0.get_ne (by decide)]) (by rw [hum0.get_ne (by decide)]) (by rw [hum0.get_ne (by decide)])
      (by rw [hum0.get_eq (by decide), show sC.getReg .x0 = 0#64 from rfl]; rfl)
      (hregC.of_regUpdate hum0 rfl) hum0.2 (fun _ h1 h2 => by omega)
  exact ⟨sM, (rm0.thenDo rlp).mono (by omega) (by omega), hpcM, hraM, ha0M, ha2M, hx15M, hx16M, hx17M, hregM, hmemM⟩

private theorem rdiv10_sub_spec {regions : MemoryRegions} {s0 aSlot tmpSlot retIdx : Nat} {sRef : State}
    (hv : ScratchValid s0 regions)
    (haS : aSlot < NUM_SLOTS) (htmp : tmpSlot < NUM_SLOTS) (hne_at : aSlot ≠ tmpSlot) :
    ∀ {sC : State},
    sC.pc = pcAt 1220 → sC.getReg .x1 = pcAt retIdx →
    sC.getReg .x10 = word (slotAddr s0 aSlot) →
    sC.getReg .x12 = word (slotAddr s0 tmpSlot) →
    readUN 10 sC.getMem (slotAddr s0 tmpSlot) ≤ readUN 10 sC.getMem (slotAddr s0 aSlot) →
    LeafRegsPreserved sRef sC →
    ∃ sU, BoundedRuns regions RiscvArtifact.image sC sU 150 150 ∧
      sU.pc = pcAt 1237 ∧ sU.getReg .x1 = pcAt retIdx ∧
      sU.getReg .x10 = word (slotAddr s0 aSlot) ∧
      sU.getReg .x12 = word (slotAddr s0 tmpSlot) ∧
      sU.getReg .x15 = sC.getReg .x15 ∧ sU.getReg .x16 = sC.getReg .x16 ∧ sU.getReg .x17 = sC.getReg .x17 ∧
      LeafRegsPreserved sRef sU ∧ MemOnlySlot s0 aSlot sC sU ∧
      readUN 10 sU.getMem (slotAddr s0 aSlot) =
        readUN 10 sC.getMem (slotAddr s0 aSlot) - readUN 10 sC.getMem (slotAddr s0 tmpSlot) := by
  intro sC hpcC hraC ha0C ha2C hleC hregC
  obtain ⟨su1, ru1, hpcu1, huu1⟩ := exec_addi (regions := regions) hpcC (by decide) dec_1220
  obtain ⟨su2, ru2, hpcu2, huu2⟩ := exec_addi (regions := regions) hpcu1 (by decide) dec_1221
  obtain ⟨su3, ru3, hpcu3, huu3⟩ := exec_addi (regions := regions) hpcu2 (by decide) dec_1222
  have hlpSub : ∀ (rem i : Nat) {sK : State}, i + rem = 10 →
      sK.pc = pcAt 1223 → sK.getReg .x1 = pcAt retIdx →
      sK.getReg .x10 = word (slotAddr s0 aSlot) →
      sK.getReg .x12 = word (slotAddr s0 tmpSlot) →
      sK.getReg .x15 = sC.getReg .x15 → sK.getReg .x16 = sC.getReg .x16 → sK.getReg .x17 = sC.getReg .x17 →
      sK.getReg .x5 = word i → sK.getReg .x7 = word 10 → (sK.getReg .x6).toNat ≤ 1 →
      LeafRegsPreserved sRef sK → MemOnlySlot s0 aSlot sC sK →
      (∀ j, i ≤ j → j < 10 → sK.getMem (word (slotAddr s0 aSlot + 8 * j)) =
        sC.getMem (word (slotAddr s0 aSlot + 8 * j))) →
      readUN i sK.getMem (slotAddr s0 aSlot) + readUN i sC.getMem (slotAddr s0 tmpSlot) =
        readUN i sC.getMem (slotAddr s0 aSlot) + (sK.getReg .x6).toNat * 2 ^ (64 * i) →
      ∃ sU, BoundedRuns regions RiscvArtifact.image sK sU (14 * rem + 1) (14 * rem + 1) ∧
        sU.pc = pcAt 1237 ∧ sU.getReg .x1 = pcAt retIdx ∧
        sU.getReg .x10 = word (slotAddr s0 aSlot) ∧
        sU.getReg .x12 = word (slotAddr s0 tmpSlot) ∧
        sU.getReg .x15 = sC.getReg .x15 ∧ sU.getReg .x16 = sC.getReg .x16 ∧ sU.getReg .x17 = sC.getReg .x17 ∧
        LeafRegsPreserved sRef sU ∧ MemOnlySlot s0 aSlot sC sU ∧
        ∃ b : Nat, readUN 10 sU.getMem (slotAddr s0 aSlot) + readUN 10 sC.getMem (slotAddr s0 tmpSlot) =
          readUN 10 sC.getMem (slotAddr s0 aSlot) + b * 2 ^ 640 := by
    intro rem
    induction rem with
    | zero =>
      intro i sK hir hpcK hraK ha0K ha2K hx15K hx16K hx17K hx5K hx7K hx6K hregK hmemK _ hinvK
      obtain ⟨sd, rd, hpcd, hrgd, hmed⟩ := exec_bge (regions := regions) (tgtIdx := 1237) hpcK (by decide) dec_1223 (by decide)
      have hge : BitVec.slt (sK.getReg .x5) (sK.getReg .x7) = false := by
        rw [hx5K, hx7K]; exact slt_word_false_r (by omega) (by omega) (by omega)
      rw [if_pos hge] at hpcd
      have hi10 : i = 10 := by omega
      subst hi10
      exact ⟨sd, rd.mono (by omega) (by omega), hpcd, (hrgd .x1).trans hraK,
        (hrgd .x10).trans ha0K, (hrgd .x12).trans ha2K,
        (hrgd .x15).trans hx15K, (hrgd .x16).trans hx16K, (hrgd .x17).trans hx17K,
        hregK.of_regEq hrgd, hmemK.of_memEq hmed, (sK.getReg .x6).toNat,
        by rw [readUN_congr (fun _ _ => hmed _)]; exact hinvK⟩
    | succ rem ih =>
      intro i sK hir hpcK hraK ha0K ha2K hx15K hx16K hx17K hx5K hx7K hx6K hregK hmemK haUn hinvK
      have hi_lt : i < 10 := by omega
      have hi_L : i < LIMBS := by unfold LIMBS; omega
      obtain ⟨sd1, rd1, hpcd1, hrgd1, hmed1⟩ := exec_bge (regions := regions) (tgtIdx := 1237) hpcK (by decide) dec_1223 (by decide)
      have hlt : BitVec.slt (sK.getReg .x5) (sK.getReg .x7) = true := by
        rw [hx5K, hx7K, slt_word_iff_r (by omega) (by omega)]; exact hi_lt
      rw [if_neg (by rw [hlt]; decide)] at hpcd1
      obtain ⟨sd2, rd2, hpcd2, hud2⟩ := exec_slli (regions := regions) hpcd1 (by decide) dec_1224
      obtain ⟨sd3, rd3, hpcd3, hud3⟩ := exec_add (regions := regions) hpcd2 (by decide) dec_1225
      have haA : sd3.getReg .x29 + signExtend12 (0#12) = word (slotAddr s0 aSlot + 8 * i) := by
        rw [add_sext_zero, hud3.get_eq (by decide), hud2.get_ne (by decide), hrgd1 .x10, ha0K,
            hud2.get_eq (by decide), hrgd1 .x5, hx5K, word_shl3_r (by omega), word_add_nat]
      obtain ⟨sd4, rd4, hpcd4, hud4⟩ := exec_ld hpcd3 (by decide) dec_1226 haA
        (hv.limb_inMem haS hi_L) (hv.limb_aligned _ _) (hv.perm aSlot haS i hi_L).1
      obtain ⟨sd5, rd5, hpcd5, hud5⟩ := exec_add (regions := regions) hpcd4 (by decide) dec_1227
      have htmpA : sd5.getReg .x13 + signExtend12 (0#12) = word (slotAddr s0 tmpSlot + 8 * i) := by
        rw [add_sext_zero, hud5.get_eq (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide),
            hud2.get_ne (by decide), hrgd1 .x12, ha2K, hud4.get_ne (by decide), hud3.get_ne (by decide),
            hud2.get_eq (by decide), hrgd1 .x5, hx5K, word_shl3_r (by omega), word_add_nat]
      obtain ⟨sd6, rd6, hpcd6, hud6⟩ := exec_ld hpcd5 (by decide) dec_1228 htmpA
        (hv.limb_inMem htmp hi_L) (hv.limb_aligned _ _) (hv.perm tmpSlot htmp i hi_L).1
      obtain ⟨sd7, rd7, hpcd7, hud7⟩ := exec_sub (regions := regions) hpcd6 (by decide) dec_1229
      obtain ⟨sd8, rd8, hpcd8, hud8⟩ := exec_sltu (regions := regions) hpcd7 (by decide) dec_1230
      obtain ⟨sd9, rd9, hpcd9, hud9⟩ := exec_sub (regions := regions) hpcd8 (by decide) dec_1231
      obtain ⟨sd10, rd10, hpcd10, hud10⟩ := exec_sltu (regions := regions) hpcd9 (by decide) dec_1232
      obtain ⟨sd11, rd11, hpcd11, hud11⟩ := exec_or (regions := regions) hpcd10 (by decide) dec_1233
      have haA11 : sd11.getReg .x29 + signExtend12 (0#12) = word (slotAddr s0 aSlot + 8 * i) := by
        rw [hud11.get_ne (by decide), hud10.get_ne (by decide), hud9.get_ne (by decide), hud8.get_ne (by decide),
            hud7.get_ne (by decide), hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide)]; exact haA
      obtain ⟨sd12, rd12, hpcd12, hrgd12, hsdd12⟩ := exec_sd hpcd11 (by decide) dec_1234 haA11
        (hv.limb_inMem haS hi_L) (hv.limb_aligned _ _) (hv.perm aSlot haS i hi_L).2
      obtain ⟨sd13, rd13, hpcd13, hud13⟩ := exec_addi (regions := regions) hpcd12 (by decide) dec_1235
      obtain ⟨sd14, rd14, hpcd14, hud14⟩ := exec_jal (regions := regions) (tgtIdx := 1223) hpcd13 (by decide) dec_1236 (by decide)
      have rstep := rd1.thenDo rd2 |>.thenDo rd3 |>.thenDo rd4 |>.thenDo rd5 |>.thenDo rd6 |>.thenDo rd7
        |>.thenDo rd8 |>.thenDo rd9 |>.thenDo rd10 |>.thenDo rd11 |>.thenDo rd12 |>.thenDo rd13 |>.thenDo rd14
      have hmem11_K : ∀ a, sd11.getMem a = sK.getMem a := fun a => by
        rw [hud11.2, hud10.2, hud9.2, hud8.2, hud7.2, hud6.2, hud5.2, hud4.2, hud3.2, hud2.2, hmed1]
      have hmem14 : MemOnlySlot s0 aSlot sC sd14 :=
        (((hmemK.of_memEq hmem11_K).of_sd hi_L hsdd12).of_memEq hud13.2).of_memEq hud14.2
      have hreg14 : LeafRegsPreserved sRef sd14 :=
        (((((((((((((hregK.of_regEq hrgd1).of_regUpdate hud2 rfl).of_regUpdate hud3 rfl).of_regUpdate hud4 rfl).of_regUpdate hud5 rfl).of_regUpdate hud6 rfl).of_regUpdate hud7 rfl).of_regUpdate hud8 rfl).of_regUpdate hud9 rfl).of_regUpdate hud10 rfl).of_regUpdate hud11 rfl).of_regEq hrgd12).of_regUpdate hud13 rfl).of_regUpdate hud14 rfl
      set wa := sC.getMem (word (slotAddr s0 aSlot + 8 * i))
      set wd := sC.getMem (word (slotAddr s0 tmpSlot + 8 * i))
      set bw := sK.getReg .x6
      have hwa : sd6.getReg .x30 = wa := by
        rw [hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_eq (by decide), hud3.2, hud2.2, hmed1]
        exact haUn i le_rfl hi_lt
      have hwd : sd6.getReg .x14 = wd := by
        rw [hud6.get_eq (by decide), hud5.2, hud4.2, hud3.2, hud2.2, hmed1]
        exact hmemK _ (fun j2 hj2 => slot_addr_ne hv.inMem htmp haS hi_L hj2 (Or.inl hne_at.symm))
      have hbw_s8 : sd8.getReg .x6 = bw := by
        rw [hud8.get_ne (by decide), hud7.get_ne (by decide), hud6.get_ne (by decide), hud5.get_ne (by decide),
            hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x6]
      have ht1 : sd7.getReg .x31 = wa - wd := by rw [hud7.get_eq (by decide), hwa, hwd]
      have hb1 : sd8.getReg .x13 = if BitVec.ult wa wd then 1 else 0 := by
        rw [hud8.get_eq (by decide), hud7.get_ne (by decide), hwa, hud7.get_ne (by decide), hwd]
      have hres : sd11.getReg .x30 = (wa - wd) - bw := by
        rw [hud11.get_ne (by decide), hud10.get_ne (by decide), hud9.get_eq (by decide), hud8.get_ne (by decide), ht1, hbw_s8]
      have hb2 : sd10.getReg .x31 = if BitVec.ult (wa - wd) bw then 1 else 0 := by
        rw [hud10.get_eq (by decide), hud9.get_ne (by decide), hud8.get_ne (by decide), ht1, hud9.get_ne (by decide), hbw_s8]
      have hbout : sd14.getReg .x6 = (if BitVec.ult wa wd then 1 else 0) ||| (if BitVec.ult (wa - wd) bw then 1 else 0) := by
        rw [hud14.get_ne (by decide), hud13.get_ne (by decide), hrgd12 .x6, hud11.get_eq (by decide),
            hud10.get_ne (by decide), hud9.get_ne (by decide), hb1, hb2]
      have ⟨hstep_eq, hbout_le⟩ := bv64_sub_borrow_step wa wd bw hx6K
      have hinv14 : readUN (i + 1) sd14.getMem (slotAddr s0 aSlot) + readUN (i + 1) sC.getMem (slotAddr s0 tmpSlot) =
          readUN (i + 1) sC.getMem (slotAddr s0 aSlot) + (sd14.getReg .x6).toNat * 2 ^ (64 * (i + 1)) := by
        rw [readUN_succ, readUN_succ, readUN_succ]
        have hprev : readUN i sd14.getMem (slotAddr s0 aSlot) = readUN i sK.getMem (slotAddr s0 aSlot) := by
          apply readUN_congr; intro j hj
          rw [hud14.2, hud13.2, hsdd12,
              if_neg (slot_addr_ne hv.inMem haS haS (by omega) hi_L (Or.inr (by omega))), hmem11_K]
        have hcur : sd14.getMem (word (slotAddr s0 aSlot + 8 * i)) = (wa - wd) - bw := by
          rw [hud14.2, hud13.2, hsdd12, if_pos rfl, hres]
        rw [hprev, hcur, hbout]
        have hpow : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
          rw [show 64 * (i + 1) = 64 + 64 * i by omega, pow_add]
        rw [hpow]
        have hstep_mul : (((wa - wd) - bw).toNat + wd.toNat + bw.toNat) * 2 ^ (64 * i) =
            (wa.toNat + ((if BitVec.ult wa wd then (1 : Word) else 0) |||
              (if BitVec.ult (wa - wd) bw then 1 else 0)).toNat * 2 ^ 64) * 2 ^ (64 * i) := by rw [hstep_eq]
        linarith [hinvK, hstep_mul]
      have haUn14 : ∀ j, i + 1 ≤ j → j < 10 →
          sd14.getMem (word (slotAddr s0 aSlot + 8 * j)) = sC.getMem (word (slotAddr s0 aSlot + 8 * j)) := by
        intro j hj1 hj2
        rw [hud14.2, hud13.2, hsdd12,
            if_neg (slot_addr_ne hv.inMem haS haS (by unfold LIMBS; omega) hi_L (Or.inr (by omega))), hmem11_K]
        exact haUn j (by omega) hj2
      obtain ⟨sU, rrest, hpcU, hraU, ha0U, ha2U, hx15U, hx16U, hx17U, hregU, hmemU, hdoneU⟩ :=
        ih (i + 1) (by omega) hpcd14
          (by rw [hud14.get_ne (by decide), hud13.get_ne (by decide), hrgd12 .x1, hud11.get_ne (by decide), hud10.get_ne (by decide), hud9.get_ne (by decide), hud8.get_ne (by decide), hud7.get_ne (by decide), hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x1, hraK])
          (by rw [hud14.get_ne (by decide), hud13.get_ne (by decide), hrgd12 .x10, hud11.get_ne (by decide), hud10.get_ne (by decide), hud9.get_ne (by decide), hud8.get_ne (by decide), hud7.get_ne (by decide), hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x10, ha0K])
          (by rw [hud14.get_ne (by decide), hud13.get_ne (by decide), hrgd12 .x12, hud11.get_ne (by decide), hud10.get_ne (by decide), hud9.get_ne (by decide), hud8.get_ne (by decide), hud7.get_ne (by decide), hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x12, ha2K])
          (by rw [hud14.get_ne (by decide), hud13.get_ne (by decide), hrgd12 .x15, hud11.get_ne (by decide), hud10.get_ne (by decide), hud9.get_ne (by decide), hud8.get_ne (by decide), hud7.get_ne (by decide), hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x15, hx15K])
          (by rw [hud14.get_ne (by decide), hud13.get_ne (by decide), hrgd12 .x16, hud11.get_ne (by decide), hud10.get_ne (by decide), hud9.get_ne (by decide), hud8.get_ne (by decide), hud7.get_ne (by decide), hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x16, hx16K])
          (by rw [hud14.get_ne (by decide), hud13.get_ne (by decide), hrgd12 .x17, hud11.get_ne (by decide), hud10.get_ne (by decide), hud9.get_ne (by decide), hud8.get_ne (by decide), hud7.get_ne (by decide), hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x17, hx17K])
          (by rw [hud14.get_ne (by decide), hud13.get_eq (by decide), hrgd12 .x5, hud11.get_ne (by decide), hud10.get_ne (by decide), hud9.get_ne (by decide), hud8.get_ne (by decide), hud7.get_ne (by decide), hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x5, hx5K, word_add_one_r])
          (by rw [hud14.get_ne (by decide), hud13.get_ne (by decide), hrgd12 .x7, hud11.get_ne (by decide), hud10.get_ne (by decide), hud9.get_ne (by decide), hud8.get_ne (by decide), hud7.get_ne (by decide), hud6.get_ne (by decide), hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x7, hx7K])
          (by rw [hbout]; exact hbout_le) hreg14 hmem14 haUn14 hinv14
      exact ⟨sU, (rstep.thenDo rrest).mono (by omega) (by omega), hpcU, hraU, ha0U, ha2U, hx15U, hx16U, hx17U, hregU, hmemU, hdoneU⟩
  have hmem3u : ∀ a, su3.getMem a = sC.getMem a := fun a => by rw [huu3.2, huu2.2, huu1.2]
  obtain ⟨sU, rlp, hpcU, hraU, ha0U, ha2U, hx15U, hx16U, hx17U, hregU, hmemU, b, hbEq⟩ :=
    hlpSub 10 0 rfl hpcu3
      (by rw [huu3.get_ne (by decide), huu2.get_ne (by decide), huu1.get_ne (by decide), hraC])
      (by rw [huu3.get_ne (by decide), huu2.get_ne (by decide), huu1.get_ne (by decide), ha0C])
      (by rw [huu3.get_ne (by decide), huu2.get_ne (by decide), huu1.get_ne (by decide), ha2C])
      (by rw [huu3.get_ne (by decide), huu2.get_ne (by decide), huu1.get_ne (by decide)])
      (by rw [huu3.get_ne (by decide), huu2.get_ne (by decide), huu1.get_ne (by decide)])
      (by rw [huu3.get_ne (by decide), huu2.get_ne (by decide), huu1.get_ne (by decide)])
      (by rw [huu3.get_ne (by decide), huu2.get_ne (by decide), huu1.get_eq (by decide), show sC.getReg .x0 = 0#64 from rfl]; rfl)
      (by rw [huu3.get_eq (by decide), show su2.getReg .x0 = 0#64 from rfl]; rfl)
      (by rw [huu3.get_ne (by decide), huu2.get_eq (by decide), show su1.getReg .x0 = 0#64 from rfl]; decide)
      (((hregC.of_regUpdate huu1 rfl).of_regUpdate huu2 rfl).of_regUpdate huu3 rfl)
      (MemOnlySlot.of_memEq (fun _ _ => rfl) hmem3u)
      (fun j _ _ => hmem3u _)
      (by rw [readUN_zero, readUN_zero, readUN_zero, huu3.get_ne (by decide), huu2.get_eq (by decide), show su1.getReg .x0 = 0#64 from rfl]; rfl)
  have hltA := readUN_lt 10 sC.getMem (slotAddr s0 aSlot)
  have hltU := readUN_lt 10 sU.getMem (slotAddr s0 aSlot)
  have hb0 : b = 0 := by
    by_contra hne
    have : 2 ^ 640 ≤ b * 2 ^ 640 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [hb0, zero_mul, add_zero] at hbEq
  exact ⟨sU, (ru1.thenDo ru2 |>.thenDo ru3 |>.thenDo rlp).mono (by omega) (by omega), hpcU, hraU, ha0U, ha2U,
    hx15U, hx16U, hx17U, hregU, hmemU, by omega⟩

theorem rdiv10_small_spec {regions : MemoryRegions} {s0 aSlot bSlot tmpSlot retIdx : Nat} {s : State}
    (hv : ScratchValid s0 regions)
    (haS : aSlot < NUM_SLOTS) (hbS : bSlot < NUM_SLOTS) (htmp : tmpSlot < NUM_SLOTS)
    (hne_ab : aSlot ≠ bSlot) (hne_at : aSlot ≠ tmpSlot) (hne_bt : bSlot ≠ tmpSlot)
    (hret : retIdx < 2 ^ 40)
    (hb_pos : 0 < readSN 10 s.getMem (slotAddr s0 bSlot))
    (hb_le : readSN 10 s.getMem (slotAddr s0 bSlot) ≤ (2 : Int) ^ 504)
    (ha_abs : |readSN 10 s.getMem (slotAddr s0 aSlot)| ≤ (2 : Int) ^ 523)
    (hq_lo : -((2 : Int) ^ 15) ≤ rdivInt (readSN 10 s.getMem (slotAddr s0 aSlot)) (readSN 10 s.getMem (slotAddr s0 bSlot)))
    (hq_hi : rdivInt (readSN 10 s.getMem (slotAddr s0 aSlot)) (readSN 10 s.getMem (slotAddr s0 bSlot)) < (2 : Int) ^ 15)
    (hpc : s.pc = pcAt 1145) (hra : s.getReg .x1 = pcAt retIdx)
    (ha0 : s.getReg .x10 = word (slotAddr s0 aSlot))
    (ha1 : s.getReg .x11 = word (slotAddr s0 bSlot))
    (ha2 : s.getReg .x12 = word (slotAddr s0 tmpSlot)) :
    ∃ fin, BoundedRuns regions RiscvArtifact.image s fin 5900 5900 ∧
      fin.pc = pcAt retIdx ∧ LeafRegsPreserved s fin ∧
      MemOnlySlots s0 [aSlot, tmpSlot] s fin ∧
      fin.getReg .x10 = BitVec.ofInt 64
        (rdivInt (readSN 10 s.getMem (slotAddr s0 aSlot)) (readSN 10 s.getMem (slotAddr s0 bSlot))) := by
  set aVal : Int := readSN 10 s.getMem (slotAddr s0 aSlot)
  set bVal : Int := readSN 10 s.getMem (slotAddr s0 bSlot)
  set NVal : Int := 2 * aVal + bVal
  set DNat : Nat := (2 * bVal).toNat
  have hDNat_eq : (DNat : Int) = 2 * bVal := Int.toNat_of_nonneg (by omega)
  have hDNat_pos : 0 < DNat := by omega
  have hb_u_eq : (readUN 10 s.getMem (slotAddr s0 bSlot) : Int) = bVal := by
    have hS := readSN_eq_readUN (n := 10) (by decide) s.getMem (slotAddr s0 bSlot)
    have hlt := readUN_lt 10 s.getMem (slotAddr s0 bSlot)
    by_cases h : readUN 10 s.getMem (slotAddr s0 bSlot) < 2 ^ (64 * 10 - 1)
    · rw [if_pos h] at hS; exact hS.symm
    · rw [if_neg h] at hS; dsimp only [bVal] at hb_pos; omega
  have hb_unat : readUN 10 s.getMem (slotAddr s0 bSlot) = bVal.toNat := by
    have : ((bVal.toNat : Nat) : Int) = bVal := Int.toNat_of_nonneg (by omega)
    omega
  have hD_fit : DNat * 2 ^ 15 < 2 ^ 640 := by
    have h1 : (DNat : Int) * (2 : Int) ^ 15 ≤ (2 : Int) ^ 520 := by
      rw [hDNat_eq]
      have h520 : 2 * (2 : Int) ^ 504 * (2 : Int) ^ 15 = (2 : Int) ^ 520 := by
        rw [← pow_succ', ← pow_add]
      have hle2 : 2 * bVal ≤ 2 * (2 : Int) ^ 504 := mul_le_mul_of_nonneg_left hb_le (by decide)
      exact (mul_le_mul_of_nonneg_right hle2 (by positivity)).trans_eq h520
    have h2 : (2 : Int) ^ 520 < (2 : Int) ^ 640 := pow_lt_pow_right₀ (by decide) (by decide)
    exact_mod_cast (lt_of_le_of_lt h1 h2)
  -- Stage 1 (1246..1266 -> 1267): `aSlot := 2 * a + b` (mod 2^640) -> `readSN 10 = NVal`
  have hstage1 : ∃ s1, BoundedRuns regions RiscvArtifact.image s s1 180 180 ∧
      s1.pc = pcAt 1166 ∧ s1.getReg .x1 = pcAt retIdx ∧
      s1.getReg .x10 = word (slotAddr s0 aSlot) ∧
      s1.getReg .x11 = word (slotAddr s0 bSlot) ∧
      s1.getReg .x12 = word (slotAddr s0 tmpSlot) ∧
      LeafRegsPreserved s s1 ∧ MemOnlySlot s0 aSlot s s1 ∧
      readSN 10 s1.getMem (slotAddr s0 aSlot) = NVal := by
    obtain ⟨sa1, ra1, hpca1, hua1⟩ := exec_addi (regions := regions) hpc (by decide) dec_1145
    obtain ⟨sa2, ra2, hpca2, hua2⟩ := exec_addi (regions := regions) hpca1 (by decide) dec_1146
    obtain ⟨sa3, ra3, hpca3, hua3⟩ := exec_addi (regions := regions) hpca2 (by decide) dec_1147
    obtain ⟨sa4, ra4, hpca4, hua4⟩ := exec_addi (regions := regions) hpca3 (by decide) dec_1148
    have hlp1 : ∀ (rem i : Nat) {sC : State}, i + rem = 10 →
        sC.pc = pcAt 1149 → sC.getReg .x1 = pcAt retIdx →
        sC.getReg .x10 = word (slotAddr s0 aSlot) →
        sC.getReg .x11 = word (slotAddr s0 bSlot) →
        sC.getReg .x12 = word (slotAddr s0 tmpSlot) →
        sC.getReg .x5 = word i → sC.getReg .x28 = word 10 →
        (sC.getReg .x6).toNat ≤ 1 → (sC.getReg .x7).toNat ≤ 1 →
        LeafRegsPreserved s sC → MemOnlySlot s0 aSlot s sC →
        (∀ j, i ≤ j → j < 10 → sC.getMem (word (slotAddr s0 aSlot + 8 * j)) =
          s.getMem (word (slotAddr s0 aSlot + 8 * j))) →
        readUN i sC.getMem (slotAddr s0 aSlot) + ((sC.getReg .x6).toNat + (sC.getReg .x7).toNat) * 2 ^ (64 * i) =
          2 * readUN i s.getMem (slotAddr s0 aSlot) + readUN i s.getMem (slotAddr s0 bSlot) →
        ∃ s1, BoundedRuns regions RiscvArtifact.image sC s1 (17 * rem + 1) (17 * rem + 1) ∧
          s1.pc = pcAt 1166 ∧ s1.getReg .x1 = pcAt retIdx ∧
          s1.getReg .x10 = word (slotAddr s0 aSlot) ∧
          s1.getReg .x11 = word (slotAddr s0 bSlot) ∧
          s1.getReg .x12 = word (slotAddr s0 tmpSlot) ∧
          LeafRegsPreserved s s1 ∧ MemOnlySlot s0 aSlot s s1 ∧
          ∃ k : Nat, readUN 10 s1.getMem (slotAddr s0 aSlot) + k * 2 ^ 640 =
            2 * readUN 10 s.getMem (slotAddr s0 aSlot) + readUN 10 s.getMem (slotAddr s0 bSlot) := by
      intro rem
      induction rem with
      | zero =>
        intro i sC hir hpcC hraC ha0C ha1C ha2C hx5C hx28C hx6C hx7C hregC hmemC _ hinvC
        obtain ⟨sb, rb, hpcb, hrgb, hmeb⟩ := exec_bge (regions := regions) (tgtIdx := 1166) hpcC (by decide) dec_1149 (by decide)
        have hge : BitVec.slt (sC.getReg .x5) (sC.getReg .x28) = false := by
          rw [hx5C, hx28C]; exact slt_word_false_r (by omega) (by omega) (by omega)
        rw [if_pos hge] at hpcb
        have hi10 : i = 10 := by omega
        subst hi10
        exact ⟨sb, rb.mono (by omega) (by omega), hpcb, (hrgb .x1).trans hraC,
          (hrgb .x10).trans ha0C, (hrgb .x11).trans ha1C, (hrgb .x12).trans ha2C,
          hregC.of_regEq hrgb, hmemC.of_memEq hmeb,
          (sC.getReg .x6).toNat + (sC.getReg .x7).toNat,
          by rw [readUN_congr (fun _ _ => hmeb _)]; exact hinvC⟩
      | succ rem ih =>
        intro i sC hir hpcC hraC ha0C ha1C ha2C hx5C hx28C hx6C hx7C hregC hmemC haUn hinvC
        have hi_lt : i < 10 := by omega
        have hi_L : i < LIMBS := by unfold LIMBS; omega
        obtain ⟨sb1, rb1, hpcb1, hrgb1, hmeb1⟩ := exec_bge (regions := regions) (tgtIdx := 1166) hpcC (by decide) dec_1149 (by decide)
        have hlt : BitVec.slt (sC.getReg .x5) (sC.getReg .x28) = true := by
          rw [hx5C, hx28C, slt_word_iff_r (by omega) (by omega)]; exact hi_lt
        rw [if_neg (by rw [hlt]; decide)] at hpcb1
        obtain ⟨sb2, rb2, hpcb2, hub2⟩ := exec_slli (regions := regions) hpcb1 (by decide) dec_1150
        obtain ⟨sb3, rb3, hpcb3, hub3⟩ := exec_add (regions := regions) hpcb2 (by decide) dec_1151
        have haA : sb3.getReg .x30 + signExtend12 (0#12) = word (slotAddr s0 aSlot + 8 * i) := by
          rw [add_sext_zero, hub3.get_eq (by decide), hub2.get_ne (by decide), hrgb1 .x10, ha0C,
              hub2.get_eq (by decide), hrgb1 .x5, hx5C, word_shl3_r (by omega), word_add_nat]
        obtain ⟨sb4, rb4, hpcb4, hub4⟩ := exec_ld hpcb3 (by decide) dec_1152 haA
          (hv.limb_inMem haS hi_L) (hv.limb_aligned _ _) (hv.perm aSlot haS i hi_L).1
        obtain ⟨sb5, rb5, hpcb5, hub5⟩ := exec_add (regions := regions) hpcb4 (by decide) dec_1153
        have hbA : sb5.getReg .x13 + signExtend12 (0#12) = word (slotAddr s0 bSlot + 8 * i) := by
          rw [add_sext_zero, hub5.get_eq (by decide), hub4.get_ne (by decide), hub3.get_ne (by decide),
              hub2.get_ne (by decide), hrgb1 .x11, ha1C, hub4.get_ne (by decide), hub3.get_ne (by decide),
              hub2.get_eq (by decide), hrgb1 .x5, hx5C, word_shl3_r (by omega), word_add_nat]
        obtain ⟨sb6, rb6, hpcb6, hub6⟩ := exec_ld hpcb5 (by decide) dec_1154 hbA
          (hv.limb_inMem hbS hi_L) (hv.limb_aligned _ _) (hv.perm bSlot hbS i hi_L).1
        obtain ⟨sb7, rb7, hpcb7, hub7⟩ := exec_slli (regions := regions) hpcb6 (by decide) dec_1155
        obtain ⟨sb8, rb8, hpcb8, hub8⟩ := exec_or (regions := regions) hpcb7 (by decide) dec_1156
        obtain ⟨sb9, rb9, hpcb9, hub9⟩ := exec_srli (regions := regions) hpcb8 (by decide) dec_1157
        obtain ⟨sb10, rb10, hpcb10, hub10⟩ := exec_add (regions := regions) hpcb9 (by decide) dec_1158
        obtain ⟨sb11, rb11, hpcb11, hub11⟩ := exec_sltu (regions := regions) hpcb10 (by decide) dec_1159
        obtain ⟨sb12, rb12, hpcb12, hub12⟩ := exec_add (regions := regions) hpcb11 (by decide) dec_1160
        obtain ⟨sb13, rb13, hpcb13, hub13⟩ := exec_sltu (regions := regions) hpcb12 (by decide) dec_1161
        obtain ⟨sb14, rb14, hpcb14, hub14⟩ := exec_or (regions := regions) hpcb13 (by decide) dec_1162
        have haA14 : sb14.getReg .x30 + signExtend12 (0#12) = word (slotAddr s0 aSlot + 8 * i) := by
          rw [hub14.get_ne (by decide), hub13.get_ne (by decide), hub12.get_ne (by decide), hub11.get_ne (by decide),
              hub10.get_ne (by decide), hub9.get_ne (by decide), hub8.get_ne (by decide), hub7.get_ne (by decide),
              hub6.get_ne (by decide), hub5.get_ne (by decide), hub4.get_ne (by decide)]; exact haA
        obtain ⟨sb15, rb15, hpcb15, hrgb15, hsdb15⟩ := exec_sd hpcb14 (by decide) dec_1163 haA14
          (hv.limb_inMem haS hi_L) (hv.limb_aligned _ _) (hv.perm aSlot haS i hi_L).2
        obtain ⟨sb16, rb16, hpcb16, hub16⟩ := exec_addi (regions := regions) hpcb15 (by decide) dec_1164
        obtain ⟨sb17, rb17, hpcb17, hub17⟩ := exec_jal (regions := regions) (tgtIdx := 1149) hpcb16 (by decide) dec_1165 (by decide)
        have rstep := rb1.thenDo rb2 |>.thenDo rb3 |>.thenDo rb4 |>.thenDo rb5 |>.thenDo rb6
          |>.thenDo rb7 |>.thenDo rb8 |>.thenDo rb9 |>.thenDo rb10 |>.thenDo rb11 |>.thenDo rb12
          |>.thenDo rb13 |>.thenDo rb14 |>.thenDo rb15 |>.thenDo rb16 |>.thenDo rb17
        have hreg17 : LeafRegsPreserved s sb17 :=
          ((((((((((((((((hregC.of_regEq hrgb1).of_regUpdate hub2 rfl).of_regUpdate hub3 rfl).of_regUpdate hub4 rfl).of_regUpdate hub5 rfl).of_regUpdate hub6 rfl).of_regUpdate hub7 rfl).of_regUpdate hub8 rfl).of_regUpdate hub9 rfl).of_regUpdate hub10 rfl).of_regUpdate hub11 rfl).of_regUpdate hub12 rfl).of_regUpdate hub13 rfl).of_regUpdate hub14 rfl).of_regEq hrgb15).of_regUpdate hub16 rfl).of_regUpdate hub17 rfl
        have hmem14_C : ∀ a, sb14.getMem a = sC.getMem a := fun a => by
          rw [hub14.2, hub13.2, hub12.2, hub11.2, hub10.2, hub9.2, hub8.2, hub7.2, hub6.2, hub5.2, hub4.2, hub3.2, hub2.2, hmeb1]
        have hmem17 : MemOnlySlot s0 aSlot s sb17 :=
          (((hmemC.of_memEq hmem14_C).of_sd hi_L hsdb15).of_memEq hub16.2).of_memEq hub17.2
        set wa := s.getMem (word (slotAddr s0 aSlot + 8 * i))
        set wb := s.getMem (word (slotAddr s0 bSlot + 8 * i))
        set sc := sC.getReg .x6
        set ac := sC.getReg .x7
        have hwa : sb6.getReg .x31 = wa := by
          rw [hub6.get_ne (by decide), hub5.get_ne (by decide), hub4.get_eq (by decide), hub3.2, hub2.2, hmeb1]
          exact haUn i le_rfl hi_lt
        have hwb : sb6.getReg .x14 = wb := by
          rw [hub6.get_eq (by decide), hub5.2, hub4.2, hub3.2, hub2.2, hmeb1]
          exact hmemC _ (fun j2 hj2 => slot_addr_ne hv.inMem hbS haS hi_L hj2 (Or.inl hne_ab.symm))
        have hsc_s7 : sb7.getReg .x6 = sc := by
          rw [hub7.get_ne (by decide), hub6.get_ne (by decide), hub5.get_ne (by decide), hub4.get_ne (by decide), hub3.get_ne (by decide), hub2.get_ne (by decide), hrgb1 .x6]
        have hac_s11 : sb11.getReg .x7 = ac := by
          rw [hub11.get_ne (by decide), hub10.get_ne (by decide), hub9.get_ne (by decide), hub8.get_ne (by decide), hub7.get_ne (by decide), hub6.get_ne (by decide), hub5.get_ne (by decide), hub4.get_ne (by decide), hub3.get_ne (by decide), hub2.get_ne (by decide), hrgb1 .x7]
        have hlo1 : sb8.getReg .x15 = (wa <<< (1#6).toNat) ||| sc := by
          rw [hub8.get_eq (by decide), hub7.get_eq (by decide), hwa, hsc_s7]
        have hsc_out : sb17.getReg .x6 = wa >>> (63#6).toNat := by
          rw [hub17.get_ne (by decide), hub16.get_ne (by decide), hrgb15 .x6, hub14.get_ne (by decide),
              hub13.get_ne (by decide), hub12.get_ne (by decide), hub11.get_ne (by decide), hub10.get_ne (by decide),
              hub9.get_eq (by decide), hub8.get_ne (by decide), hub7.get_ne (by decide), hwa]
        set lo1 := (wa <<< (1#6).toNat) ||| sc
        have ht1 : sb10.getReg .x16 = lo1 + wb := by
          rw [hub10.get_eq (by decide), hub9.get_ne (by decide), hlo1, hub9.get_ne (by decide), hub8.get_ne (by decide), hub7.get_ne (by decide), hwb]
        have hc1 : sb11.getReg .x17 = if BitVec.ult (lo1 + wb) lo1 then 1 else 0 := by
          rw [hub11.get_eq (by decide), ht1, hub10.get_ne (by decide), hub9.get_ne (by decide), hlo1]
        have hres : sb14.getReg .x15 = (lo1 + wb) + ac := by
          rw [hub14.get_ne (by decide), hub13.get_ne (by decide), hub12.get_eq (by decide), hub11.get_ne (by decide), ht1, hac_s11]
        have hc2 : sb13.getReg .x31 = if BitVec.ult ((lo1 + wb) + ac) (lo1 + wb) then 1 else 0 := by
          rw [hub13.get_eq (by decide), hub12.get_eq (by decide), hub12.get_ne (by decide), hub11.get_ne (by decide), ht1, hac_s11]
        have hac_out : sb17.getReg .x7 =
            (if BitVec.ult (lo1 + wb) lo1 then 1 else 0) ||| (if BitVec.ult ((lo1 + wb) + ac) (lo1 + wb) then 1 else 0) := by
          rw [hub17.get_ne (by decide), hub16.get_ne (by decide), hrgb15 .x7, hub14.get_eq (by decide),
              hub13.get_ne (by decide), hub12.get_ne (by decide), hc1, hc2]
        have ⟨hsh1_eq, hsc_le⟩ := bv64_shl1_or wa sc hx6C
        have ⟨hadd_eq, hac_le⟩ := bv64_add_carry_step lo1 wb ac hx7C
        have hinv17 : readUN (i + 1) sb17.getMem (slotAddr s0 aSlot) + ((sb17.getReg .x6).toNat + (sb17.getReg .x7).toNat) * 2 ^ (64 * (i + 1)) =
            2 * readUN (i + 1) s.getMem (slotAddr s0 aSlot) + readUN (i + 1) s.getMem (slotAddr s0 bSlot) := by
          rw [readUN_succ, readUN_succ, readUN_succ]
          have hprev : readUN i sb17.getMem (slotAddr s0 aSlot) = readUN i sC.getMem (slotAddr s0 aSlot) := by
            apply readUN_congr; intro j hj
            rw [hub17.2, hub16.2, hsdb15,
                if_neg (slot_addr_ne hv.inMem haS haS (by omega) hi_L (Or.inr (by omega))), hmem14_C]
          have hcur : sb17.getMem (word (slotAddr s0 aSlot + 8 * i)) = (lo1 + wb) + ac := by
            rw [hub17.2, hub16.2, hsdb15, if_pos rfl, hres]
          rw [hprev, hcur, hsc_out, hac_out]
          have hpow : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
            rw [show 64 * (i + 1) = 64 + 64 * i by omega, pow_add]
          rw [hpow]
          have hstep : ((lo1 + wb) + ac).toNat +
              ((wa >>> (63#6).toNat).toNat + ((if BitVec.ult (lo1 + wb) lo1 then (1 : Word) else 0) |||
                (if BitVec.ult ((lo1 + wb) + ac) (lo1 + wb) then 1 else 0)).toNat) * 2 ^ 64 =
              2 * wa.toNat + wb.toNat + sc.toNat + ac.toNat := by
            dsimp only [lo1] at hadd_eq ⊢; linarith [hsh1_eq, hadd_eq]
          calc readUN i sC.getMem (slotAddr s0 aSlot) + ((lo1 + wb) + ac).toNat * 2 ^ (64 * i) +
                ((wa >>> (63#6).toNat).toNat + ((if BitVec.ult (lo1 + wb) lo1 then (1 : Word) else 0) |||
                  (if BitVec.ult ((lo1 + wb) + ac) (lo1 + wb) then 1 else 0)).toNat) * (2 ^ 64 * 2 ^ (64 * i))
              = readUN i sC.getMem (slotAddr s0 aSlot) +
                (((lo1 + wb) + ac).toNat + ((wa >>> (63#6).toNat).toNat + ((if BitVec.ult (lo1 + wb) lo1 then (1 : Word) else 0) |||
                  (if BitVec.ult ((lo1 + wb) + ac) (lo1 + wb) then 1 else 0)).toNat) * 2 ^ 64) * 2 ^ (64 * i) := by ring
            _ = readUN i sC.getMem (slotAddr s0 aSlot) + (2 * wa.toNat + wb.toNat + sc.toNat + ac.toNat) * 2 ^ (64 * i) := by rw [hstep]
            _ = (readUN i sC.getMem (slotAddr s0 aSlot) + (sc.toNat + ac.toNat) * 2 ^ (64 * i)) + (2 * wa.toNat + wb.toNat) * 2 ^ (64 * i) := by ring
            _ = (2 * readUN i s.getMem (slotAddr s0 aSlot) + readUN i s.getMem (slotAddr s0 bSlot)) + (2 * wa.toNat + wb.toNat) * 2 ^ (64 * i) := by rw [hinvC]
            _ = 2 * (readUN i s.getMem (slotAddr s0 aSlot) + wa.toNat * 2 ^ (64 * i)) +
                (readUN i s.getMem (slotAddr s0 bSlot) + wb.toNat * 2 ^ (64 * i)) := by ring
        have haUn17 : ∀ j, i + 1 ≤ j → j < 10 →
            sb17.getMem (word (slotAddr s0 aSlot + 8 * j)) = s.getMem (word (slotAddr s0 aSlot + 8 * j)) := by
          intro j hj1 hj2
          rw [hub17.2, hub16.2, hsdb15,
              if_neg (slot_addr_ne hv.inMem haS haS (by unfold LIMBS; omega) hi_L (Or.inr (by omega))), hmem14_C]
          exact haUn j (by omega) hj2
        obtain ⟨s1, rrest, hpc1, hra1, ha01, ha11, ha21, hreg1, hmem1, hdone1⟩ :=
          ih (i + 1) (by omega) hpcb17
            (by rw [hub17.get_ne (by decide), hub16.get_ne (by decide), hrgb15 .x1, hub14.get_ne (by decide), hub13.get_ne (by decide), hub12.get_ne (by decide), hub11.get_ne (by decide), hub10.get_ne (by decide), hub9.get_ne (by decide), hub8.get_ne (by decide), hub7.get_ne (by decide), hub6.get_ne (by decide), hub5.get_ne (by decide), hub4.get_ne (by decide), hub3.get_ne (by decide), hub2.get_ne (by decide), hrgb1 .x1, hraC])
            (by rw [hub17.get_ne (by decide), hub16.get_ne (by decide), hrgb15 .x10, hub14.get_ne (by decide), hub13.get_ne (by decide), hub12.get_ne (by decide), hub11.get_ne (by decide), hub10.get_ne (by decide), hub9.get_ne (by decide), hub8.get_ne (by decide), hub7.get_ne (by decide), hub6.get_ne (by decide), hub5.get_ne (by decide), hub4.get_ne (by decide), hub3.get_ne (by decide), hub2.get_ne (by decide), hrgb1 .x10, ha0C])
            (by rw [hub17.get_ne (by decide), hub16.get_ne (by decide), hrgb15 .x11, hub14.get_ne (by decide), hub13.get_ne (by decide), hub12.get_ne (by decide), hub11.get_ne (by decide), hub10.get_ne (by decide), hub9.get_ne (by decide), hub8.get_ne (by decide), hub7.get_ne (by decide), hub6.get_ne (by decide), hub5.get_ne (by decide), hub4.get_ne (by decide), hub3.get_ne (by decide), hub2.get_ne (by decide), hrgb1 .x11, ha1C])
            (by rw [hub17.get_ne (by decide), hub16.get_ne (by decide), hrgb15 .x12, hub14.get_ne (by decide), hub13.get_ne (by decide), hub12.get_ne (by decide), hub11.get_ne (by decide), hub10.get_ne (by decide), hub9.get_ne (by decide), hub8.get_ne (by decide), hub7.get_ne (by decide), hub6.get_ne (by decide), hub5.get_ne (by decide), hub4.get_ne (by decide), hub3.get_ne (by decide), hub2.get_ne (by decide), hrgb1 .x12, ha2C])
            (by rw [hub17.get_ne (by decide), hub16.get_eq (by decide), hrgb15 .x5, hub14.get_ne (by decide), hub13.get_ne (by decide), hub12.get_ne (by decide), hub11.get_ne (by decide), hub10.get_ne (by decide), hub9.get_ne (by decide), hub8.get_ne (by decide), hub7.get_ne (by decide), hub6.get_ne (by decide), hub5.get_ne (by decide), hub4.get_ne (by decide), hub3.get_ne (by decide), hub2.get_ne (by decide), hrgb1 .x5, hx5C, word_add_one_r])
            (by rw [hub17.get_ne (by decide), hub16.get_ne (by decide), hrgb15 .x28, hub14.get_ne (by decide), hub13.get_ne (by decide), hub12.get_ne (by decide), hub11.get_ne (by decide), hub10.get_ne (by decide), hub9.get_ne (by decide), hub8.get_ne (by decide), hub7.get_ne (by decide), hub6.get_ne (by decide), hub5.get_ne (by decide), hub4.get_ne (by decide), hub3.get_ne (by decide), hub2.get_ne (by decide), hrgb1 .x28, hx28C])
            (by rw [hsc_out]; exact hsc_le) (by rw [hac_out]; exact hac_le)
            hreg17 hmem17 haUn17 hinv17
        exact ⟨s1, (rstep.thenDo rrest).mono (by omega) (by omega), hpc1, hra1, ha01, ha11, ha21, hreg1, hmem1, hdone1⟩
    have hmem4 : ∀ a, sa4.getMem a = s.getMem a := fun a => by rw [hua4.2, hua3.2, hua2.2, hua1.2]
    obtain ⟨s1, rlp, hpc1, hra1, ha01, ha11, ha21, hreg1, hmem1, k, hkEq⟩ :=
      hlp1 10 0 rfl hpca4
        (by rw [hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hua1.get_ne (by decide), hra])
        (by rw [hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hua1.get_ne (by decide), ha0])
        (by rw [hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hua1.get_ne (by decide), ha1])
        (by rw [hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hua1.get_ne (by decide), ha2])
        (by rw [hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_ne (by decide), hua1.get_eq (by decide), show s.getReg .x0 = 0#64 from rfl]; rfl)
        (by rw [hua4.get_eq (by decide), show sa3.getReg .x0 = 0#64 from rfl]; rfl)
        (by rw [hua4.get_ne (by decide), hua3.get_ne (by decide), hua2.get_eq (by decide), show sa1.getReg .x0 = 0#64 from rfl]; decide)
        (by rw [hua4.get_ne (by decide), hua3.get_eq (by decide), show sa2.getReg .x0 = 0#64 from rfl]; decide)
        (((((LeafRegsPreserved.refl s).of_regUpdate hua1 rfl).of_regUpdate hua2 rfl).of_regUpdate hua3 rfl).of_regUpdate hua4 rfl)
        (MemOnlySlot.of_memEq (fun _ _ => rfl) hmem4)
        (fun j _ _ => hmem4 _)
        (by rw [readUN_zero, readUN_zero, readUN_zero, hua4.get_ne (by decide), hua4.get_ne (by decide),
                hua3.get_eq (by decide), hua3.get_ne (by decide), hua2.get_eq (by decide),
                show sa1.getReg .x0 = 0#64 from rfl, show sa2.getReg .x0 = 0#64 from rfl]; rfl)
    have hN_eq : readSN 10 s1.getMem (slotAddr s0 aSlot) = NVal := by
      have hN_abs : |NVal| < (2 : Int) ^ 639 := by
        have h1 : |2 * aVal + bVal| ≤ 2 * |aVal| + |bVal| := by
          have := abs_add_le (2 * aVal) bVal; rw [abs_mul, abs_of_pos (by decide : (0 : Int) < 2)] at this; exact this
        have h2 : |bVal| ≤ (2 : Int) ^ 504 := by rw [abs_of_pos hb_pos]; exact hb_le
        have h3 : (2 : Int) ^ 504 ≤ (2 : Int) ^ 523 := pow_le_pow_right₀ (by decide) (by decide)
        have h523_pos : (0 : Int) < (2 : Int) ^ 523 := pow_pos (by decide) 523
        have h4a : 3 * (2 : Int) ^ 523 < 4 * (2 : Int) ^ 523 := mul_lt_mul_of_pos_right (by decide) h523_pos
        have h4b : 4 * (2 : Int) ^ 523 = (2 : Int) ^ 525 := by
          rw [show (4 : Int) = (2 : Int) ^ 2 from rfl, ← pow_add]
        have h4c : (2 : Int) ^ 525 < (2 : Int) ^ 639 := pow_lt_pow_right₀ (by decide) (by decide)
        calc |NVal| = |2 * aVal + bVal| := rfl
          _ ≤ 2 * |aVal| + |bVal| := h1
          _ ≤ 2 * (2 : Int) ^ 523 + (2 : Int) ^ 523 :=
              add_le_add (mul_le_mul_of_nonneg_left ha_abs (by decide)) (h2.trans h3)
          _ = 3 * (2 : Int) ^ 523 := by ring
          _ < 4 * (2 : Int) ^ 523 := h4a
          _ = (2 : Int) ^ 525 := h4b
          _ < (2 : Int) ^ 639 := h4c
      have ⟨hNlo, hNhi⟩ := abs_lt.mp hN_abs
      apply readSN_of_modEq (n := 10) (by decide) (by exact le_of_lt hNlo) hNhi
      have hmodA : ((readUN 10 s.getMem (slotAddr s0 aSlot) : Int) - aVal) % (2 : Int) ^ (64 * 10) = 0 :=
        readSN_modEq (n := 10) (by decide) s.getMem (slotAddr s0 aSlot)
      have hmodB : ((readUN 10 s.getMem (slotAddr s0 bSlot) : Int) - bVal) % (2 : Int) ^ (64 * 10) = 0 :=
        readSN_modEq (n := 10) (by decide) s.getMem (slotAddr s0 bSlot)
      have hkI : (readUN 10 s1.getMem (slotAddr s0 aSlot) : Int) + (k : Int) * (2 : Int) ^ 640 =
          2 * (readUN 10 s.getMem (slotAddr s0 aSlot) : Int) + (readUN 10 s.getMem (slotAddr s0 bSlot) : Int) := by
        exact_mod_cast hkEq
      have hrew : (readUN 10 s1.getMem (slotAddr s0 aSlot) : Int) - NVal =
          (2 * ((readUN 10 s.getMem (slotAddr s0 aSlot) : Int) - aVal) +
           ((readUN 10 s.getMem (slotAddr s0 bSlot) : Int) - bVal)) +
          (-(k : Int)) * (2 : Int) ^ (64 * 10) := by
        dsimp only [NVal]; rw [show 64 * 10 = 640 from rfl]; linarith
      rw [hrew, Int.add_emod, Int.add_emod (2 * _), Int.mul_emod, hmodA, hmodB, Int.mul_emod_left]
      simp
    exact ⟨s1, (ra1.thenDo ra2 |>.thenDo ra3 |>.thenDo ra4 |>.thenDo rlp).mono (by omega) (by omega),
      hpc1, hra1, ha01, ha11, ha21, hreg1, hmem1, hN_eq⟩
  obtain ⟨s1, r1, hpc1, hra1, ha01, ha11, ha21, hreg1, hmem1, hN_s1⟩ := hstage1
  have hb_s1 : readUN 10 s1.getMem (slotAddr s0 bSlot) = bVal.toNat := by
    rw [hmem1.readUN_other (by decide) hv.inMem haS hbS hne_ab.symm, hb_unat]
  -- Stage 2 (1267..1280 -> 1281): `tmpSlot := b << 16 = DNat * 2^15`
  have hstage2 : ∃ s2, BoundedRuns regions RiscvArtifact.image s1 s2 120 120 ∧
      s2.pc = pcAt 1180 ∧ s2.getReg .x1 = pcAt retIdx ∧
      s2.getReg .x10 = word (slotAddr s0 aSlot) ∧
      s2.getReg .x12 = word (slotAddr s0 tmpSlot) ∧
      LeafRegsPreserved s1 s2 ∧ MemOnlySlot s0 tmpSlot s1 s2 ∧
      readUN 10 s2.getMem (slotAddr s0 tmpSlot) = DNat * 2 ^ 15 := by
    obtain ⟨sb1, rb1, hpcb1, hub1⟩ := exec_addi (regions := regions) hpc1 (by decide) dec_1166
    obtain ⟨sb2, rb2, hpcb2, hub2⟩ := exec_addi (regions := regions) hpcb1 (by decide) dec_1167
    obtain ⟨sb3, rb3, hpcb3, hub3⟩ := exec_addi (regions := regions) hpcb2 (by decide) dec_1168
    have hlp2 : ∀ (rem i : Nat) {sC : State}, i + rem = 10 →
        sC.pc = pcAt 1169 → sC.getReg .x1 = pcAt retIdx →
        sC.getReg .x10 = word (slotAddr s0 aSlot) →
        sC.getReg .x11 = word (slotAddr s0 bSlot) →
        sC.getReg .x12 = word (slotAddr s0 tmpSlot) →
        sC.getReg .x5 = word i → sC.getReg .x28 = word 10 →
        (sC.getReg .x6).toNat < 2 ^ 16 →
        LeafRegsPreserved s1 sC → MemOnlySlot s0 tmpSlot s1 sC →
        readUN i sC.getMem (slotAddr s0 tmpSlot) + (sC.getReg .x6).toNat * 2 ^ (64 * i) =
          readUN i s1.getMem (slotAddr s0 bSlot) * 2 ^ 16 →
        ∃ s2, BoundedRuns regions RiscvArtifact.image sC s2 (11 * rem + 1) (11 * rem + 1) ∧
          s2.pc = pcAt 1180 ∧ s2.getReg .x1 = pcAt retIdx ∧
          s2.getReg .x10 = word (slotAddr s0 aSlot) ∧
          s2.getReg .x12 = word (slotAddr s0 tmpSlot) ∧
          LeafRegsPreserved s1 s2 ∧ MemOnlySlot s0 tmpSlot s1 s2 ∧
          ∃ c : Nat, readUN 10 s2.getMem (slotAddr s0 tmpSlot) + c * 2 ^ 640 =
            readUN 10 s1.getMem (slotAddr s0 bSlot) * 2 ^ 16 := by
      intro rem
      induction rem with
      | zero =>
        intro i sC hir hpcC hraC ha0C ha1C ha2C hx5C hx28C hx6C hregC hmemC hinvC
        obtain ⟨sc, rc, hpcc, hrgc, hmec⟩ := exec_bge (regions := regions) (tgtIdx := 1180) hpcC (by decide) dec_1169 (by decide)
        have hge : BitVec.slt (sC.getReg .x5) (sC.getReg .x28) = false := by
          rw [hx5C, hx28C]; exact slt_word_false_r (by omega) (by omega) (by omega)
        rw [if_pos hge] at hpcc
        have hi10 : i = 10 := by omega
        subst hi10
        exact ⟨sc, rc.mono (by omega) (by omega), hpcc, (hrgc .x1).trans hraC,
          (hrgc .x10).trans ha0C, (hrgc .x12).trans ha2C,
          hregC.of_regEq hrgc, hmemC.of_memEq hmec, (sC.getReg .x6).toNat,
          by rw [readUN_congr (fun _ _ => hmec _)]; exact hinvC⟩
      | succ rem ih =>
        intro i sC hir hpcC hraC ha0C ha1C ha2C hx5C hx28C hx6C hregC hmemC hinvC
        have hi_lt : i < 10 := by omega
        have hi_L : i < LIMBS := by unfold LIMBS; omega
        obtain ⟨sc1, rc1, hpcc1, hrgc1, hmec1⟩ := exec_bge (regions := regions) (tgtIdx := 1180) hpcC (by decide) dec_1169 (by decide)
        have hlt : BitVec.slt (sC.getReg .x5) (sC.getReg .x28) = true := by
          rw [hx5C, hx28C, slt_word_iff_r (by omega) (by omega)]; exact hi_lt
        rw [if_neg (by rw [hlt]; decide)] at hpcc1
        obtain ⟨sc2, rc2, hpcc2, huc2⟩ := exec_slli (regions := regions) hpcc1 (by decide) dec_1170
        obtain ⟨sc3, rc3, hpcc3, huc3⟩ := exec_add (regions := regions) hpcc2 (by decide) dec_1171
        have hbA : sc3.getReg .x30 + signExtend12 (0#12) = word (slotAddr s0 bSlot + 8 * i) := by
          rw [add_sext_zero, huc3.get_eq (by decide), huc2.get_ne (by decide), hrgc1 .x11, ha1C,
              huc2.get_eq (by decide), hrgc1 .x5, hx5C, word_shl3_r (by omega), word_add_nat]
        obtain ⟨sc4, rc4, hpcc4, huc4⟩ := exec_ld hpcc3 (by decide) dec_1172 hbA
          (hv.limb_inMem hbS hi_L) (hv.limb_aligned _ _) (hv.perm bSlot hbS i hi_L).1
        obtain ⟨sc5, rc5, hpcc5, huc5⟩ := exec_slli (regions := regions) hpcc4 (by decide) dec_1173
        obtain ⟨sc6, rc6, hpcc6, huc6⟩ := exec_or (regions := regions) hpcc5 (by decide) dec_1174
        obtain ⟨sc7, rc7, hpcc7, huc7⟩ := exec_srli (regions := regions) hpcc6 (by decide) dec_1175
        obtain ⟨sc8, rc8, hpcc8, huc8⟩ := exec_add (regions := regions) hpcc7 (by decide) dec_1176
        have htmpA : sc8.getReg .x30 + signExtend12 (0#12) = word (slotAddr s0 tmpSlot + 8 * i) := by
          rw [add_sext_zero, huc8.get_eq (by decide), huc7.get_ne (by decide), huc6.get_ne (by decide),
              huc5.get_ne (by decide), huc4.get_ne (by decide), huc3.get_ne (by decide), huc2.get_ne (by decide),
              hrgc1 .x12, ha2C, huc7.get_ne (by decide), huc6.get_ne (by decide), huc5.get_ne (by decide),
              huc4.get_ne (by decide), huc3.get_ne (by decide), huc2.get_eq (by decide), hrgc1 .x5, hx5C,
              word_shl3_r (by omega), word_add_nat]
        obtain ⟨sc9, rc9, hpcc9, hrgc9, hsdc9⟩ := exec_sd hpcc8 (by decide) dec_1177 htmpA
          (hv.limb_inMem htmp hi_L) (hv.limb_aligned _ _) (hv.perm tmpSlot htmp i hi_L).2
        obtain ⟨sc10, rc10, hpcc10, huc10⟩ := exec_addi (regions := regions) hpcc9 (by decide) dec_1178
        obtain ⟨sc11, rc11, hpcc11, huc11⟩ := exec_jal (regions := regions) (tgtIdx := 1169) hpcc10 (by decide) dec_1179 (by decide)
        have rstep := rc1.thenDo rc2 |>.thenDo rc3 |>.thenDo rc4 |>.thenDo rc5 |>.thenDo rc6
          |>.thenDo rc7 |>.thenDo rc8 |>.thenDo rc9 |>.thenDo rc10 |>.thenDo rc11
        have hreg11 : LeafRegsPreserved s1 sc11 :=
          ((((((((((hregC.of_regEq hrgc1).of_regUpdate huc2 rfl).of_regUpdate huc3 rfl).of_regUpdate huc4 rfl).of_regUpdate huc5 rfl).of_regUpdate huc6 rfl).of_regUpdate huc7 rfl).of_regUpdate huc8 rfl).of_regEq hrgc9).of_regUpdate huc10 rfl).of_regUpdate huc11 rfl
        have hmem8_C : ∀ a, sc8.getMem a = sC.getMem a := fun a => by
          rw [huc8.2, huc7.2, huc6.2, huc5.2, huc4.2, huc3.2, huc2.2, hmec1]
        have hmem11 : MemOnlySlot s0 tmpSlot s1 sc11 :=
          (((hmemC.of_memEq hmem8_C).of_sd hi_L hsdc9).of_memEq huc10.2).of_memEq huc11.2
        set wb := s1.getMem (word (slotAddr s0 bSlot + 8 * i))
        set cw := sC.getReg .x6
        have hwb : sc4.getReg .x31 = wb := by
          rw [huc4.get_eq (by decide), huc3.2, huc2.2, hmec1]
          exact hmemC _ (fun j2 hj2 => slot_addr_ne hv.inMem hbS htmp hi_L hj2 (Or.inl hne_bt))
        have hcw_s5 : sc5.getReg .x6 = cw := by
          rw [huc5.get_ne (by decide), huc4.get_ne (by decide), huc3.get_ne (by decide), huc2.get_ne (by decide), hrgc1 .x6]
        have hres : sc8.getReg .x14 = (wb <<< (16#6).toNat) ||| cw := by
          rw [huc8.get_ne (by decide), huc7.get_ne (by decide), huc6.get_eq (by decide), huc5.get_eq (by decide), hwb, hcw_s5]
        have hcout : sc11.getReg .x6 = wb >>> (48#6).toNat := by
          rw [huc11.get_ne (by decide), huc10.get_ne (by decide), hrgc9 .x6, huc8.get_ne (by decide),
              huc7.get_eq (by decide), huc6.get_ne (by decide), huc5.get_ne (by decide), hwb]
        have ⟨hstep_eq, hcout_lt⟩ := bv64_shl16_or wb cw hx6C
        have hinv11 : readUN (i + 1) sc11.getMem (slotAddr s0 tmpSlot) + (sc11.getReg .x6).toNat * 2 ^ (64 * (i + 1)) =
            readUN (i + 1) s1.getMem (slotAddr s0 bSlot) * 2 ^ 16 := by
          rw [readUN_succ, readUN_succ]
          have hprev : readUN i sc11.getMem (slotAddr s0 tmpSlot) = readUN i sC.getMem (slotAddr s0 tmpSlot) := by
            apply readUN_congr; intro j hj
            rw [huc11.2, huc10.2, hsdc9,
                if_neg (slot_addr_ne hv.inMem htmp htmp (by omega) hi_L (Or.inr (by omega))), hmem8_C]
          have hcur : sc11.getMem (word (slotAddr s0 tmpSlot + 8 * i)) = (wb <<< (16#6).toNat) ||| cw := by
            rw [huc11.2, huc10.2, hsdc9, if_pos rfl, hres]
          rw [hprev, hcur, hcout]
          have hpow : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
            rw [show 64 * (i + 1) = 64 + 64 * i by omega, pow_add]
          rw [hpow]
          calc readUN i sC.getMem (slotAddr s0 tmpSlot) + ((wb <<< (16#6).toNat) ||| cw).toNat * 2 ^ (64 * i) +
                (wb >>> (48#6).toNat).toNat * (2 ^ 64 * 2 ^ (64 * i))
              = readUN i sC.getMem (slotAddr s0 tmpSlot) +
                (((wb <<< (16#6).toNat) ||| cw).toNat + (wb >>> (48#6).toNat).toNat * 2 ^ 64) * 2 ^ (64 * i) := by ring
            _ = readUN i sC.getMem (slotAddr s0 tmpSlot) + (wb.toNat * 2 ^ 16 + cw.toNat) * 2 ^ (64 * i) := by rw [hstep_eq]
            _ = (readUN i sC.getMem (slotAddr s0 tmpSlot) + cw.toNat * 2 ^ (64 * i)) + wb.toNat * 2 ^ 16 * 2 ^ (64 * i) := by ring
            _ = readUN i s1.getMem (slotAddr s0 bSlot) * 2 ^ 16 + wb.toNat * 2 ^ 16 * 2 ^ (64 * i) := by rw [hinvC]
            _ = (readUN i s1.getMem (slotAddr s0 bSlot) + wb.toNat * 2 ^ (64 * i)) * 2 ^ 16 := by ring
        obtain ⟨s2, rrest, hpc2, hra2, ha02, ha22, hreg2, hmem2, hdone2⟩ :=
          ih (i + 1) (by omega) hpcc11
            (by rw [huc11.get_ne (by decide), huc10.get_ne (by decide), hrgc9 .x1, huc8.get_ne (by decide), huc7.get_ne (by decide), huc6.get_ne (by decide), huc5.get_ne (by decide), huc4.get_ne (by decide), huc3.get_ne (by decide), huc2.get_ne (by decide), hrgc1 .x1, hraC])
            (by rw [huc11.get_ne (by decide), huc10.get_ne (by decide), hrgc9 .x10, huc8.get_ne (by decide), huc7.get_ne (by decide), huc6.get_ne (by decide), huc5.get_ne (by decide), huc4.get_ne (by decide), huc3.get_ne (by decide), huc2.get_ne (by decide), hrgc1 .x10, ha0C])
            (by rw [huc11.get_ne (by decide), huc10.get_ne (by decide), hrgc9 .x11, huc8.get_ne (by decide), huc7.get_ne (by decide), huc6.get_ne (by decide), huc5.get_ne (by decide), huc4.get_ne (by decide), huc3.get_ne (by decide), huc2.get_ne (by decide), hrgc1 .x11, ha1C])
            (by rw [huc11.get_ne (by decide), huc10.get_ne (by decide), hrgc9 .x12, huc8.get_ne (by decide), huc7.get_ne (by decide), huc6.get_ne (by decide), huc5.get_ne (by decide), huc4.get_ne (by decide), huc3.get_ne (by decide), huc2.get_ne (by decide), hrgc1 .x12, ha2C])
            (by rw [huc11.get_ne (by decide), huc10.get_eq (by decide), hrgc9 .x5, huc8.get_ne (by decide), huc7.get_ne (by decide), huc6.get_ne (by decide), huc5.get_ne (by decide), huc4.get_ne (by decide), huc3.get_ne (by decide), huc2.get_ne (by decide), hrgc1 .x5, hx5C, word_add_one_r])
            (by rw [huc11.get_ne (by decide), huc10.get_ne (by decide), hrgc9 .x28, huc8.get_ne (by decide), huc7.get_ne (by decide), huc6.get_ne (by decide), huc5.get_ne (by decide), huc4.get_ne (by decide), huc3.get_ne (by decide), huc2.get_ne (by decide), hrgc1 .x28, hx28C])
            (by rw [hcout]; exact hcout_lt) hreg11 hmem11 hinv11
        exact ⟨s2, (rstep.thenDo rrest).mono (by omega) (by omega), hpc2, hra2, ha02, ha22, hreg2, hmem2, hdone2⟩
    have hmem3 : ∀ a, sb3.getMem a = s1.getMem a := fun a => by rw [hub3.2, hub2.2, hub1.2]
    obtain ⟨s2, rlp, hpc2, hra2, ha02, ha22, hreg2, hmem2, c, hcEq⟩ :=
      hlp2 10 0 rfl hpcb3
        (by rw [hub3.get_ne (by decide), hub2.get_ne (by decide), hub1.get_ne (by decide), hra1])
        (by rw [hub3.get_ne (by decide), hub2.get_ne (by decide), hub1.get_ne (by decide), ha01])
        (by rw [hub3.get_ne (by decide), hub2.get_ne (by decide), hub1.get_ne (by decide), ha11])
        (by rw [hub3.get_ne (by decide), hub2.get_ne (by decide), hub1.get_ne (by decide), ha21])
        (by rw [hub3.get_ne (by decide), hub2.get_ne (by decide), hub1.get_eq (by decide), show s1.getReg .x0 = 0#64 from rfl]; rfl)
        (by rw [hub3.get_eq (by decide), show sb2.getReg .x0 = 0#64 from rfl]; rfl)
        (by rw [hub3.get_ne (by decide), hub2.get_eq (by decide), show sb1.getReg .x0 = 0#64 from rfl]; decide)
        ((((LeafRegsPreserved.refl s1).of_regUpdate hub1 rfl).of_regUpdate hub2 rfl).of_regUpdate hub3 rfl)
        (MemOnlySlot.of_memEq (fun _ _ => rfl) hmem3)
        (by rw [readUN_zero, readUN_zero, hub3.get_ne (by decide), hub2.get_eq (by decide), show sb1.getReg .x0 = 0#64 from rfl]; rfl)
    have hD_eq : bVal.toNat * 2 ^ 16 = DNat * 2 ^ 15 := by
      have : DNat = 2 * bVal.toNat := by omega
      rw [this, show (2 : Nat) ^ 16 = 2 * 2 ^ 15 by decide]; ring
    rw [hb_s1, hD_eq] at hcEq
    have hc0 : c = 0 := by
      by_contra hne
      have : 2 ^ 640 ≤ c * 2 ^ 640 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [hc0, zero_mul, add_zero] at hcEq
    exact ⟨s2, (rb1.thenDo rb2 |>.thenDo rb3 |>.thenDo rlp).mono (by omega) (by omega),
      hpc2, hra2, ha02, ha22, hreg2, hmem2, hcEq⟩
  obtain ⟨s2, r2, hpc2, hra2, ha02, ha22, hreg2, hmem2, hD_s2⟩ := hstage2
  have hN_s2 : readSN 10 s2.getMem (slotAddr s0 aSlot) = NVal := by
    rw [hmem2.readSN_other (by decide) hv.inMem htmp haS hne_at, hN_s1]
  -- Stage 3 (1281..1293 -> 1294): sign check + bitwise NOT if `NVal < 0`
  set Nabs : Nat := if NVal < 0 then (-NVal - 1).toNat else NVal.toNat
  have hNabs_lt : Nabs < DNat * 2 ^ 15 := by
    dsimp only [Nabs]
    unfold rdivInt at hq_lo hq_hi
    split_ifs with hneg
    · have hdiv_ge : -((2 : Int) ^ 15) ≤ NVal / (2 * bVal) := hq_lo
      have hrem_nn : 0 ≤ NVal % (2 * bVal) := Int.emod_nonneg _ (by omega)
      have hdecomp : 2 * bVal * (NVal / (2 * bVal)) + NVal % (2 * bVal) = NVal := Int.mul_ediv_add_emod NVal (2 * bVal)
      have hNge : -((2 : Int) ^ 15) * (2 * bVal) ≤ NVal := by
        have hmul := mul_le_mul_of_nonneg_right hdiv_ge (show (0 : Int) ≤ 2 * bVal by omega)
        linarith
      have : -NVal - 1 < (2 * bVal) * (2 : Int) ^ 15 := by linarith
      have h1 : ((-NVal - 1).toNat : Int) = -NVal - 1 := Int.toNat_of_nonneg (by omega)
      have h2 : ((DNat * 2 ^ 15 : Nat) : Int) = (2 * bVal) * (2 : Int) ^ 15 := by push_cast; rw [hDNat_eq]
      exact_mod_cast (by linarith : ((-NVal - 1).toNat : Int) < ((DNat * 2 ^ 15 : Nat) : Int))
    · have hdiv_le : NVal / (2 * bVal) ≤ (2 : Int) ^ 15 - 1 := by dsimp only [NVal]; omega
      have hrem_lt : NVal % (2 * bVal) < 2 * bVal := Int.emod_lt_of_pos _ (by omega)
      have hdecomp : 2 * bVal * (NVal / (2 * bVal)) + NVal % (2 * bVal) = NVal := Int.mul_ediv_add_emod NVal (2 * bVal)
      have hNlt : NVal < (2 * bVal) * (2 : Int) ^ 15 := by
        have hmul := mul_le_mul_of_nonneg_right hdiv_le (show (0 : Int) ≤ 2 * bVal by omega)
        linarith
      have h1 : (NVal.toNat : Int) = NVal := Int.toNat_of_nonneg (by omega)
      have h2 : ((DNat * 2 ^ 15 : Nat) : Int) = (2 * bVal) * (2 : Int) ^ 15 := by push_cast; rw [hDNat_eq]
      exact_mod_cast (by linarith : (NVal.toNat : Int) < ((DNat * 2 ^ 15 : Nat) : Int))
  have hstage3 : ∃ s3, BoundedRuns regions RiscvArtifact.image s2 s3 90 90 ∧
      s3.pc = pcAt 1193 ∧ s3.getReg .x1 = pcAt retIdx ∧
      s3.getReg .x10 = word (slotAddr s0 aSlot) ∧
      s3.getReg .x12 = word (slotAddr s0 tmpSlot) ∧
      s3.getReg .x17 = (if NVal < 0 then 1#64 else 0#64) ∧
      LeafRegsPreserved s2 s3 ∧ MemOnlySlot s0 aSlot s2 s3 ∧
      readUN 10 s3.getMem (slotAddr s0 aSlot) = Nabs := by
    have htopA : s2.getReg .x10 + signExtend12 (72#12) = word (slotAddr s0 aSlot + 8 * 9) := by
      rw [ha02, show signExtend12 (72#12) = word 72 from rfl, word_add_nat]
    obtain ⟨sc1, rc1, hpcc1, huc1⟩ := exec_ld hpc2 (by decide) dec_1180 htopA
      (hv.limb_inMem haS (j := 9) (by decide)) (hv.limb_aligned _ _) (hv.perm aSlot haS 9 (by decide)).1
    obtain ⟨sc2, rc2, hpcc2, huc2⟩ := exec_slt (regions := regions) hpcc1 (by decide) dec_1181
    obtain ⟨sc3, rc3, hpcc3, hrgc3, hmec3⟩ := exec_beq (regions := regions) (tgtIdx := 1193) hpcc2 (by decide) dec_1182 (by decide)
    have hmem3 : ∀ a, sc3.getMem a = s2.getMem a := fun a => by rw [hmec3, huc2.2, huc1.2]
    have hreg3 : LeafRegsPreserved s2 sc3 :=
      (((LeafRegsPreserved.refl s2).of_regUpdate huc1 rfl).of_regUpdate huc2 rfl).of_regEq hrgc3
    have hslt_N : BitVec.slt (sc1.getReg .x5) (sc1.getReg .x0) = true ↔ NVal < 0 := by
      rw [huc1.get_eq (by decide), show sc1.getReg .x0 = 0#64 from rfl, ← hN_s2]
      exact topLimbN_slt_zero_iff (n := 10) (by decide) s2.getMem (slotAddr s0 aSlot)
    have hx17_eq : sc2.getReg .x17 = if NVal < 0 then 1#64 else 0#64 := by
      rw [huc2.get_eq (by decide)]
      by_cases h : NVal < 0
      · rw [if_pos h, if_pos (hslt_N.mpr h)]; rfl
      · rw [if_neg h, if_neg (mt hslt_N.mp h)]; rfl
    by_cases hneg : NVal < 0
    · rw [if_neg (by rw [hx17_eq, if_pos hneg, show sc2.getReg .x0 = 0#64 from rfl]; decide)] at hpcc3
      obtain ⟨sc4, rc4, hpcc4, huc4⟩ := exec_addi (regions := regions) hpcc3 (by decide) dec_1183
      obtain ⟨sc5, rc5, hpcc5, huc5⟩ := exec_addi (regions := regions) hpcc4 (by decide) dec_1184
      have hlpNot : ∀ (rem i : Nat) {sC : State}, i + rem = 10 →
          sC.pc = pcAt 1185 → sC.getReg .x1 = pcAt retIdx →
          sC.getReg .x10 = word (slotAddr s0 aSlot) →
          sC.getReg .x12 = word (slotAddr s0 tmpSlot) →
          sC.getReg .x17 = 1#64 → sC.getReg .x5 = word i → sC.getReg .x28 = word 10 →
          LeafRegsPreserved s2 sC → MemOnlySlot s0 aSlot s2 sC →
          (∀ j, i ≤ j → j < 10 → sC.getMem (word (slotAddr s0 aSlot + 8 * j)) =
            s2.getMem (word (slotAddr s0 aSlot + 8 * j))) →
          readUN i sC.getMem (slotAddr s0 aSlot) + readUN i s2.getMem (slotAddr s0 aSlot) + 1 = 2 ^ (64 * i) →
          ∃ s3, BoundedRuns regions RiscvArtifact.image sC s3 (8 * rem + 1) (8 * rem + 1) ∧
            s3.pc = pcAt 1193 ∧ s3.getReg .x1 = pcAt retIdx ∧
            s3.getReg .x10 = word (slotAddr s0 aSlot) ∧
            s3.getReg .x12 = word (slotAddr s0 tmpSlot) ∧
            s3.getReg .x17 = 1#64 ∧
            LeafRegsPreserved s2 s3 ∧ MemOnlySlot s0 aSlot s2 s3 ∧
            readUN 10 s3.getMem (slotAddr s0 aSlot) + readUN 10 s2.getMem (slotAddr s0 aSlot) + 1 = 2 ^ 640 := by
        intro rem
        induction rem with
        | zero =>
          intro i sC hir hpcC hraC ha0C ha2C hx17C hx5C hx28C hregC hmemC _ hinvC
          obtain ⟨sd, rd, hpcd, hrgd, hmed⟩ := exec_bge (regions := regions) (tgtIdx := 1193) hpcC (by decide) dec_1185 (by decide)
          have hge : BitVec.slt (sC.getReg .x5) (sC.getReg .x28) = false := by
            rw [hx5C, hx28C]; exact slt_word_false_r (by omega) (by omega) (by omega)
          rw [if_pos hge] at hpcd
          have hi10 : i = 10 := by omega
          subst hi10
          exact ⟨sd, rd.mono (by omega) (by omega), hpcd, (hrgd .x1).trans hraC,
            (hrgd .x10).trans ha0C, (hrgd .x12).trans ha2C, (hrgd .x17).trans hx17C,
            hregC.of_regEq hrgd, hmemC.of_memEq hmed,
            by rw [readUN_congr (fun _ _ => hmed _)]; exact hinvC⟩
        | succ rem ih =>
          intro i sC hir hpcC hraC ha0C ha2C hx17C hx5C hx28C hregC hmemC haUn hinvC
          have hi_lt : i < 10 := by omega
          have hi_L : i < LIMBS := by unfold LIMBS; omega
          obtain ⟨sd1, rd1, hpcd1, hrgd1, hmed1⟩ := exec_bge (regions := regions) (tgtIdx := 1193) hpcC (by decide) dec_1185 (by decide)
          have hlt : BitVec.slt (sC.getReg .x5) (sC.getReg .x28) = true := by
            rw [hx5C, hx28C, slt_word_iff_r (by omega) (by omega)]; exact hi_lt
          rw [if_neg (by rw [hlt]; decide)] at hpcd1
          obtain ⟨sd2, rd2, hpcd2, hud2⟩ := exec_slli (regions := regions) hpcd1 (by decide) dec_1186
          obtain ⟨sd3, rd3, hpcd3, hud3⟩ := exec_add (regions := regions) hpcd2 (by decide) dec_1187
          have haA : sd3.getReg .x30 + signExtend12 (0#12) = word (slotAddr s0 aSlot + 8 * i) := by
            rw [add_sext_zero, hud3.get_eq (by decide), hud2.get_ne (by decide), hrgd1 .x10, ha0C,
                hud2.get_eq (by decide), hrgd1 .x5, hx5C, word_shl3_r (by omega), word_add_nat]
          obtain ⟨sd4, rd4, hpcd4, hud4⟩ := exec_ld hpcd3 (by decide) dec_1188 haA
            (hv.limb_inMem haS hi_L) (hv.limb_aligned _ _) (hv.perm aSlot haS i hi_L).1
          obtain ⟨sd5, rd5, hpcd5, hud5⟩ := exec_xori (regions := regions) hpcd4 (by decide) dec_1189
          have haA5 : sd5.getReg .x30 + signExtend12 (0#12) = word (slotAddr s0 aSlot + 8 * i) := by
            rw [hud5.get_ne (by decide), hud4.get_ne (by decide)]; exact haA
          obtain ⟨sd6, rd6, hpcd6, hrgd6, hsdd6⟩ := exec_sd hpcd5 (by decide) dec_1190 haA5
            (hv.limb_inMem haS hi_L) (hv.limb_aligned _ _) (hv.perm aSlot haS i hi_L).2
          obtain ⟨sd7, rd7, hpcd7, hud7⟩ := exec_addi (regions := regions) hpcd6 (by decide) dec_1191
          obtain ⟨sd8, rd8, hpcd8, hud8⟩ := exec_jal (regions := regions) (tgtIdx := 1185) hpcd7 (by decide) dec_1192 (by decide)
          have rstep := rd1.thenDo rd2 |>.thenDo rd3 |>.thenDo rd4 |>.thenDo rd5 |>.thenDo rd6 |>.thenDo rd7 |>.thenDo rd8
          have hmem5_C : ∀ a, sd5.getMem a = sC.getMem a := fun a => by rw [hud5.2, hud4.2, hud3.2, hud2.2, hmed1]
          have hmem8 : MemOnlySlot s0 aSlot s2 sd8 :=
            (((hmemC.of_memEq hmem5_C).of_sd hi_L hsdd6).of_memEq hud7.2).of_memEq hud8.2
          have hreg8 : LeafRegsPreserved s2 sd8 :=
            (((((((hregC.of_regEq hrgd1).of_regUpdate hud2 rfl).of_regUpdate hud3 rfl).of_regUpdate hud4 rfl).of_regUpdate hud5 rfl).of_regEq hrgd6).of_regUpdate hud7 rfl).of_regUpdate hud8 rfl
          set x := s2.getMem (word (slotAddr s0 aSlot + 8 * i))
          have hres : sd5.getReg .x31 = x ^^^ signExtend12 (4095#12) := by
            rw [hud5.get_eq (by decide), hud4.get_eq (by decide), hud3.2, hud2.2, hmed1]; rw [haUn i le_rfl hi_lt]
          have hinv8 : readUN (i + 1) sd8.getMem (slotAddr s0 aSlot) + readUN (i + 1) s2.getMem (slotAddr s0 aSlot) + 1 =
              2 ^ (64 * (i + 1)) := by
            rw [readUN_succ, readUN_succ]
            have hprev : readUN i sd8.getMem (slotAddr s0 aSlot) = readUN i sC.getMem (slotAddr s0 aSlot) := by
              apply readUN_congr; intro j hj
              rw [hud8.2, hud7.2, hsdd6,
                  if_neg (slot_addr_ne hv.inMem haS haS (by omega) hi_L (Or.inr (by omega))), hmem5_C]
            have hcur : sd8.getMem (word (slotAddr s0 aSlot + 8 * i)) = x ^^^ signExtend12 (4095#12) := by
              rw [hud8.2, hud7.2, hsdd6, if_pos rfl, hres]
            rw [hprev, hcur]
            have hnot := bv64_xor_allones x
            have hpow : 2 ^ (64 * (i + 1)) = 2 ^ 64 * 2 ^ (64 * i) := by
              rw [show 64 * (i + 1) = 64 + 64 * i by omega, pow_add]
            rw [hpow]
            have h1 : ((x ^^^ signExtend12 (4095#12)).toNat + x.toNat + 1) * 2 ^ (64 * i) = 2 ^ 64 * 2 ^ (64 * i) := by
              rw [show (x ^^^ signExtend12 (4095#12)).toNat + x.toNat + 1 = 2 ^ 64 by omega]
            linarith [hinvC, h1]
          have haUn8 : ∀ j, i + 1 ≤ j → j < 10 →
              sd8.getMem (word (slotAddr s0 aSlot + 8 * j)) = s2.getMem (word (slotAddr s0 aSlot + 8 * j)) := by
            intro j hj1 hj2
            rw [hud8.2, hud7.2, hsdd6,
                if_neg (slot_addr_ne hv.inMem haS haS (by unfold LIMBS; omega) hi_L (Or.inr (by omega))), hmem5_C]
            exact haUn j (by omega) hj2
          obtain ⟨s3, rrest, hpc3, hra3, ha03, ha23, hx173, hreg3', hmem3', hdone3⟩ :=
            ih (i + 1) (by omega) hpcd8
              (by rw [hud8.get_ne (by decide), hud7.get_ne (by decide), hrgd6 .x1, hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x1, hraC])
              (by rw [hud8.get_ne (by decide), hud7.get_ne (by decide), hrgd6 .x10, hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x10, ha0C])
              (by rw [hud8.get_ne (by decide), hud7.get_ne (by decide), hrgd6 .x12, hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x12, ha2C])
              (by rw [hud8.get_ne (by decide), hud7.get_ne (by decide), hrgd6 .x17, hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x17, hx17C])
              (by rw [hud8.get_ne (by decide), hud7.get_eq (by decide), hrgd6 .x5, hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x5, hx5C, word_add_one_r])
              (by rw [hud8.get_ne (by decide), hud7.get_ne (by decide), hrgd6 .x28, hud5.get_ne (by decide), hud4.get_ne (by decide), hud3.get_ne (by decide), hud2.get_ne (by decide), hrgd1 .x28, hx28C])
              hreg8 hmem8 haUn8 hinv8
          exact ⟨s3, (rstep.thenDo rrest).mono (by omega) (by omega), hpc3, hra3, ha03, ha23, hx173, hreg3', hmem3', hdone3⟩
      have hmem5 : ∀ a, sc5.getMem a = s2.getMem a := fun a => by rw [huc5.2, huc4.2, hmem3]
      obtain ⟨s3, rlp, hpc3, hra3, ha03, ha23, hx173, hreg3', hmem3', hnot_sum⟩ :=
        hlpNot 10 0 rfl hpcc5
          (by rw [huc5.get_ne (by decide), huc4.get_ne (by decide), hrgc3 .x1, huc2.get_ne (by decide), huc1.get_ne (by decide), hra2])
          (by rw [huc5.get_ne (by decide), huc4.get_ne (by decide), hrgc3 .x10, huc2.get_ne (by decide), huc1.get_ne (by decide), ha02])
          (by rw [huc5.get_ne (by decide), huc4.get_ne (by decide), hrgc3 .x12, huc2.get_ne (by decide), huc1.get_ne (by decide), ha22])
          (by rw [huc5.get_ne (by decide), huc4.get_ne (by decide), hrgc3 .x17, hx17_eq, if_pos hneg])
          (by rw [huc5.get_ne (by decide), huc4.get_eq (by decide), show sc3.getReg .x0 = 0#64 from rfl]; rfl)
          (by rw [huc5.get_eq (by decide), show sc4.getReg .x0 = 0#64 from rfl]; rfl)
          ((hreg3.of_regUpdate huc4 rfl).of_regUpdate huc5 rfl)
          (MemOnlySlot.of_memEq (fun _ _ => rfl) hmem5)
          (fun j _ _ => hmem5 _)
          (by rw [readUN_zero, readUN_zero]; rfl)
      have hNabs_eq : readUN 10 s3.getMem (slotAddr s0 aSlot) = Nabs := by
        have hS := readSN_eq_readUN (n := 10) (by decide) s2.getMem (slotAddr s0 aSlot)
        rw [show 64 * 10 - 1 = 639 from rfl, show 64 * 10 = 640 from rfl, hN_s2] at hS
        have hge : 2 ^ 639 ≤ readUN 10 s2.getMem (slotAddr s0 aSlot) := by
          by_contra hlt; rw [if_pos (by omega)] at hS; omega
        rw [if_neg (by omega)] at hS
        have h1 : (Nabs : Int) = -NVal - 1 := by
          dsimp only [Nabs]; rw [if_pos hneg]; exact Int.toNat_of_nonneg (by omega)
        have h2 : (readUN 10 s3.getMem (slotAddr s0 aSlot) : Int) + (readUN 10 s2.getMem (slotAddr s0 aSlot) : Int) + 1 = (2 : Int) ^ 640 := by
          exact_mod_cast hnot_sum
        omega
      exact ⟨s3, (rc1.thenDo rc2 |>.thenDo rc3 |>.thenDo rc4 |>.thenDo rc5 |>.thenDo rlp).mono (by omega) (by omega),
        hpc3, hra3, ha03, ha23, by rw [hx173, if_pos hneg], hreg3', hmem3', hNabs_eq⟩
    · rw [if_pos (by rw [hx17_eq, if_neg hneg, show sc2.getReg .x0 = 0#64 from rfl])] at hpcc3
      have hNabs_eq : readUN 10 sc3.getMem (slotAddr s0 aSlot) = Nabs := by
        rw [readUN_congr (fun _ _ => hmem3 _)]
        have hS := readSN_eq_readUN (n := 10) (by decide) s2.getMem (slotAddr s0 aSlot)
        rw [show 64 * 10 - 1 = 639 from rfl, show 64 * 10 = 640 from rfl, hN_s2] at hS
        have hlt := readUN_lt 10 s2.getMem (slotAddr s0 aSlot)
        have hlt639 : readUN 10 s2.getMem (slotAddr s0 aSlot) < 2 ^ 639 := by
          by_contra hge; rw [if_neg hge] at hS; omega
        rw [if_pos hlt639] at hS
        dsimp only [Nabs]; rw [if_neg hneg, hS, Int.toNat_natCast]
      exact ⟨sc3, (rc1.thenDo rc2 |>.thenDo rc3).mono (by omega) (by omega), hpcc3,
        by rw [hrgc3 .x1, huc2.get_ne (by decide), huc1.get_ne (by decide), hra2],
        by rw [hrgc3 .x10, huc2.get_ne (by decide), huc1.get_ne (by decide), ha02],
        by rw [hrgc3 .x12, huc2.get_ne (by decide), huc1.get_ne (by decide), ha22],
        by rw [hrgc3 .x17, hx17_eq],
        hreg3, MemOnlySlot.of_memEq (fun _ _ => rfl) hmem3, hNabs_eq⟩
  obtain ⟨s3, r3, hpc3, hra3, ha03, ha23, hx17_3, hreg3, hmem3, hN_s3⟩ := hstage3
  have hD_s3 : readUN 10 s3.getMem (slotAddr s0 tmpSlot) = DNat * 2 ^ 15 := by
    rw [hmem3.readUN_other (by decide) hv.inMem haS htmp hne_at.symm, hD_s2]
  -- Stage 4 (1294..1340 -> 1341): 15-bit restoring division loop!
  have hshr := rdiv10_shr_spec (sRef := s3) hv haS htmp hne_at (retIdx := retIdx)
  -- Main 15-bit loop (`1296..1340 -> 1341`)
  obtain ⟨sd0, rd0, hpcd0, hud0⟩ := exec_addi (regions := regions) hpc3 (by decide) dec_1193
  obtain ⟨sd1, rd1, hpcd1, hud1⟩ := exec_addi (regions := regions) hpcd0 (by decide) dec_1194
  have hdivLp : ∀ (rem q : Nat) {sC : State}, rem ≤ 15 → q < 2 ^ (15 - rem) →
      sC.pc = pcAt 1195 → sC.getReg .x1 = pcAt retIdx →
      sC.getReg .x10 = word (slotAddr s0 aSlot) →
      sC.getReg .x12 = word (slotAddr s0 tmpSlot) →
      sC.getReg .x15 = word rem → sC.getReg .x16 = word q →
      sC.getReg .x17 = (if NVal < 0 then 1#64 else 0#64) →
      LeafRegsPreserved s3 sC → MemOnlySlots s0 [aSlot, tmpSlot] s3 sC →
      readUN 10 sC.getMem (slotAddr s0 tmpSlot) = DNat * 2 ^ rem →
      readUN 10 sC.getMem (slotAddr s0 aSlot) < DNat * 2 ^ rem →
      Nabs = q * (DNat * 2 ^ rem) + readUN 10 sC.getMem (slotAddr s0 aSlot) →
      ∃ s4, BoundedRuns regions RiscvArtifact.image sC s4 (366 * rem + 1) (366 * rem + 1) ∧
        s4.pc = pcAt 1240 ∧ s4.getReg .x1 = pcAt retIdx ∧
        s4.getReg .x16 = word (Nabs / DNat) ∧
        s4.getReg .x17 = (if NVal < 0 then 1#64 else 0#64) ∧
        LeafRegsPreserved s3 s4 ∧ MemOnlySlots s0 [aSlot, tmpSlot] s3 s4 := by
    intro rem
    induction rem with
    | zero =>
      intro q sC _ _ hpcC hraC _ _ hx15C hx16C hx17C hregC hmemC _ hRlt hNeq
      obtain ⟨se, re, hpce, hrge, hmee⟩ := exec_beq (regions := regions) (tgtIdx := 1240) hpcC (by decide) dec_1195 (by decide)
      rw [if_pos (by rw [hx15C, show sC.getReg .x0 = word 0 from rfl])] at hpce
      rw [pow_zero, mul_one] at hRlt hNeq
      have hq_div : q = Nabs / DNat := by
        rw [hNeq, mul_comm q DNat, Nat.mul_add_div hDNat_pos, Nat.div_eq_of_lt hRlt, add_zero]
      exact ⟨se, re.mono (by omega) (by omega), hpce, (hrge .x1).trans hraC,
        by rw [hrge .x16, hx16C, hq_div], (hrge .x17).trans hx17C,
        hregC.of_regEq hrge, hmemC.of_memEq hmee⟩
    | succ rem ih =>
      intro q sC hrem hq_lt hpcC hraC ha0C ha2C hx15C hx16C hx17C hregC hmemC hDcur hRlt hNeq
      have hq_lt60 : q < 2 ^ 60 := lt_of_lt_of_le hq_lt (Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨se1, re1, hpce1, hrge1, hmee1⟩ := exec_beq (regions := regions) (tgtIdx := 1240) hpcC (by decide) dec_1195 (by decide)
      have hne0 : sC.getReg .x15 ≠ sC.getReg .x0 := by
        rw [hx15C, show sC.getReg .x0 = word 0 from rfl]
        intro heq; have h := congrArg BitVec.toNat heq
        unfold word at h; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)] at h; omega
      rw [if_neg hne0] at hpce1
      have hD_even : readUN 10 se1.getMem (slotAddr s0 tmpSlot) = 2 * (DNat * 2 ^ rem) := by
        rw [readUN_congr (fun _ _ => hmee1 _), hDcur, pow_succ]; ring
      obtain ⟨sS, rS, hpcS, hraS, ha0S, ha2S, hx15S, hx16S, hx17S, hregS, hmemS, hD_S⟩ :=
        hshr (DNat * 2 ^ rem) hpce1 ((hrge1 .x1).trans hraC) ((hrge1 .x10).trans ha0C) ((hrge1 .x12).trans ha2C)
          hD_even (hregC.of_regEq hrge1)
      have hR_S : readUN 10 sS.getMem (slotAddr s0 aSlot) = readUN 10 sC.getMem (slotAddr s0 aSlot) := by
        rw [hmemS.readUN_other (by decide) hv.inMem htmp haS hne_at, readUN_congr (fun _ _ => hmee1 _)]
      -- 1309: slli x16, x16, 1
      obtain ⟨se2, re2, hpce2, hue2⟩ := exec_slli (regions := regions) hpcS (by decide) dec_1208
      have hx16_2 : se2.getReg .x16 = word (2 * q) := by
        rw [hue2.get_eq (by decide), hx16S, hrge1 .x16, hx16C]; exact word_shl1_r hq_lt60
      obtain ⟨sM, rM, hpcM, hraM, ha0M, ha2M, hx15M, hx16M, hx17M, hregM, hmemM⟩ :=
        rdiv10_cmp_spec (sRef := s3) hv haS htmp hne_at (retIdx := retIdx) hpce2
          (by rw [hue2.get_ne (by decide), hraS]) (by rw [hue2.get_ne (by decide), ha0S])
          (by rw [hue2.get_ne (by decide), ha2S]) (hregS.of_regUpdate hue2 rfl)
      have hR_M : readUN 10 sM.getMem (slotAddr s0 aSlot) = readUN 10 sC.getMem (slotAddr s0 aSlot) := by
        rw [readUN_congr (fun _ _ => hmemM _), readUN_congr (fun _ _ => hue2.2 _), hR_S]
      have hD_M : readUN 10 sM.getMem (slotAddr s0 tmpSlot) = DNat * 2 ^ rem := by
        rw [readUN_congr (fun _ _ => hmemM _), readUN_congr (fun _ _ => hue2.2 _), hD_S]
      have hmem_s3_sM : MemOnlySlots s0 [aSlot, tmpSlot] s3 sM :=
        (((hmemC.of_memEq hmee1).trans (MemOnlySlots.of_slot (by simp) hmemS)).of_memEq hue2.2).of_memEq hmemM
      -- Branch on `R < D_new` vs `R ≥ D_new`
      have hbranch : ∃ (sN : State) (q' : Nat),
          BoundedRuns regions RiscvArtifact.image sM sN 152 152 ∧
          sN.pc = pcAt 1238 ∧ sN.getReg .x1 = pcAt retIdx ∧
          sN.getReg .x10 = word (slotAddr s0 aSlot) ∧
          sN.getReg .x12 = word (slotAddr s0 tmpSlot) ∧
          sN.getReg .x15 = word (rem + 1) ∧ sN.getReg .x16 = word q' ∧
          sN.getReg .x17 = (if NVal < 0 then 1#64 else 0#64) ∧
          q' < 2 ^ (15 - rem) ∧
          LeafRegsPreserved s3 sN ∧ MemOnlySlots s0 [aSlot, tmpSlot] s3 sN ∧
          readUN 10 sN.getMem (slotAddr s0 tmpSlot) = DNat * 2 ^ rem ∧
          readUN 10 sN.getMem (slotAddr s0 aSlot) < DNat * 2 ^ rem ∧
          Nabs = q' * (DNat * 2 ^ rem) + readUN 10 sN.getMem (slotAddr s0 aSlot) := by
        by_cases hltR : readUN 10 se2.getMem (slotAddr s0 aSlot) < readUN 10 se2.getMem (slotAddr s0 tmpSlot)
        · rw [if_pos hltR] at hpcM
          have hltR' : readUN 10 sC.getMem (slotAddr s0 aSlot) < DNat * 2 ^ rem := by
            rwa [readUN_congr (fun _ _ => hue2.2 _), hR_S, readUN_congr (fun _ _ => hue2.2 _), hD_S] at hltR
          refine ⟨sM, 2 * q, (BoundedRuns.zero _ _ _).mono (by omega) (by omega), hpcM, hraM, ha0M, ha2M,
            by rw [hx15M, hue2.get_ne (by decide), hx15S, hrge1 .x15, hx15C],
            by rw [hx16M, hx16_2],
            by rw [hx17M, hue2.get_ne (by decide), hx17S, hrge1 .x17, hx17C],
            ?_, hregM, hmem_s3_sM, hD_M, by rw [hR_M]; exact hltR', ?_⟩
          · have hpow : 2 ^ (15 - rem) = 2 * 2 ^ (15 - (rem + 1)) := by
              rw [show 15 - rem = 1 + (15 - (rem + 1)) by omega, pow_add, pow_one]
            omega
          · rw [hR_M]; rw [pow_succ] at hNeq; linarith
        · rw [if_neg hltR] at hpcM
          have hgeR : readUN 10 sM.getMem (slotAddr s0 tmpSlot) ≤ readUN 10 sM.getMem (slotAddr s0 aSlot) := by
            rw [hD_M, hR_M]
            rw [readUN_congr (fun _ _ => hue2.2 _), hR_S, readUN_congr (fun _ _ => hue2.2 _), hD_S] at hltR
            omega
          obtain ⟨sU, rU, hpcU, hraU, ha0U, ha2U, hx15U, hx16U, hx17U, hregU, hmemU, hR_U⟩ :=
            rdiv10_sub_spec (sRef := s3) hv haS htmp hne_at (retIdx := retIdx) hpcM hraM ha0M ha2M hgeR hregM
          obtain ⟨sN, rN, hpcN, huN⟩ := exec_ori (regions := regions) hpcU (by decide) dec_1237
          have hmem_s3_sN : MemOnlySlots s0 [aSlot, tmpSlot] s3 sN :=
            (hmem_s3_sM.trans (MemOnlySlots.of_slot (by simp) hmemU)).of_memEq huN.2
          have hD_N : readUN 10 sN.getMem (slotAddr s0 tmpSlot) = DNat * 2 ^ rem := by
            rw [readUN_congr (fun _ _ => huN.2 _), hmemU.readUN_other (by decide) hv.inMem haS htmp hne_at.symm, hD_M]
          have hR_N : readUN 10 sN.getMem (slotAddr s0 aSlot) =
              readUN 10 sC.getMem (slotAddr s0 aSlot) - DNat * 2 ^ rem := by
            rw [readUN_congr (fun _ _ => huN.2 _), hR_U, hR_M, hD_M]
          refine ⟨sN, 2 * q + 1, (rU.thenDo rN).mono (by omega) (by omega), hpcN,
            by rw [huN.get_ne (by decide), hraU], by rw [huN.get_ne (by decide), ha0U], by rw [huN.get_ne (by decide), ha2U],
            by rw [huN.get_ne (by decide), hx15U, hx15M, hue2.get_ne (by decide), hx15S, hrge1 .x15, hx15C],
            by rw [huN.get_eq (by decide), hx16U, hx16M, hx16_2]; exact word_even_ori_1 hq_lt60,
            by rw [huN.get_ne (by decide), hx17U, hx17M, hue2.get_ne (by decide), hx17S, hrge1 .x17, hx17C],
            ?_, hregU.of_regUpdate huN rfl, hmem_s3_sN, hD_N, ?_, ?_⟩
          · have hpow : 2 ^ (15 - rem) = 2 * 2 ^ (15 - (rem + 1)) := by
              rw [show 15 - rem = 1 + (15 - (rem + 1)) by omega, pow_add, pow_one]
            omega
          · rw [hR_N]; rw [pow_succ] at hRlt
            have h2d : DNat * (2 ^ rem * 2) = DNat * 2 ^ rem + DNat * 2 ^ rem := by ring
            rw [h2d] at hRlt; omega
          · rw [hR_N]; rw [pow_succ] at hNeq; rw [hD_M, hR_M] at hgeR
            have : (2 * q + 1) * (DNat * 2 ^ rem) + (readUN 10 sC.getMem (slotAddr s0 aSlot) - DNat * 2 ^ rem) =
                q * (DNat * (2 ^ rem * 2)) + readUN 10 sC.getMem (slotAddr s0 aSlot) := by
              have h1 : DNat * 2 ^ rem + (readUN 10 sC.getMem (slotAddr s0 aSlot) - DNat * 2 ^ rem) =
                  readUN 10 sC.getMem (slotAddr s0 aSlot) := by omega
              linarith
            omega
      obtain ⟨sN, q', rB, hpcN, hraN, ha0N, ha2N, hx15N, hx16N, hx17N, hq'_lt, hregN, hmemN, hDN, hRNlt, hNeq'⟩ := hbranch
      -- 1339..1340: addi x15, x15, -1; jal x0, 1296
      obtain ⟨sf1, rf1, hpcf1, huf1⟩ := exec_addi (regions := regions) hpcN (by decide) dec_1238
      obtain ⟨sf2, rf2, hpcf2, huf2⟩ := exec_jal (regions := regions) (tgtIdx := 1195) hpcf1 (by decide) dec_1239 (by decide)
      obtain ⟨s4, rrest, hpc4, hra4, hx164, hx174, hreg4, hmem4⟩ :=
        ih q' (by omega) hq'_lt hpcf2
          (by rw [huf2.get_ne (by decide), huf1.get_ne (by decide), hraN])
          (by rw [huf2.get_ne (by decide), huf1.get_ne (by decide), ha0N])
          (by rw [huf2.get_ne (by decide), huf1.get_ne (by decide), ha2N])
          (by rw [huf2.get_ne (by decide), huf1.get_eq (by decide), hx15N]; exact word_add_neg_one_r (by omega) (by omega))
          (by rw [huf2.get_ne (by decide), huf1.get_ne (by decide), hx16N])
          (by rw [huf2.get_ne (by decide), huf1.get_ne (by decide), hx17N])
          ((hregN.of_regUpdate huf1 rfl).of_regUpdate huf2 rfl)
          ((hmemN.of_memEq huf1.2).of_memEq huf2.2)
          (by rw [readUN_congr (fun _ _ => by rw [huf2.2, huf1.2])]; exact hDN)
          (by rw [readUN_congr (fun _ _ => by rw [huf2.2, huf1.2])]; exact hRNlt)
          (by rw [readUN_congr (fun _ _ => by rw [huf2.2, huf1.2])]; exact hNeq')
      have rstep := re1.thenDo rS |>.thenDo re2 |>.thenDo rM |>.thenDo rB |>.thenDo rf1 |>.thenDo rf2
      exact ⟨s4, (rstep.thenDo rrest).mono (by omega) (by omega), hpc4, hra4, hx164, hx174, hreg4, hmem4⟩
  have hmem_d1 : ∀ a, sd1.getMem a = s3.getMem a := fun a => by rw [hud1.2, hud0.2]
  obtain ⟨s4, r4, hpc4, hra4, hx164, hx174, hreg4, hmem4⟩ :=
    hdivLp 15 0 le_rfl (by decide) hpcd1
      (by rw [hud1.get_ne (by decide), hud0.get_ne (by decide), hra3])
      (by rw [hud1.get_ne (by decide), hud0.get_ne (by decide), ha03])
      (by rw [hud1.get_ne (by decide), hud0.get_ne (by decide), ha23])
      (by rw [hud1.get_eq (by decide), show sd0.getReg .x0 = 0#64 from rfl]; rfl)
      (by rw [hud1.get_ne (by decide), hud0.get_eq (by decide), show s3.getReg .x0 = 0#64 from rfl]; rfl)
      (by rw [hud1.get_ne (by decide), hud0.get_ne (by decide), hx17_3])
      (((LeafRegsPreserved.refl s3).of_regUpdate hud0 rfl).of_regUpdate hud1 rfl)
      ((MemOnlySlots.refl s0 [aSlot, tmpSlot] s3).of_memEq hmem_d1)
      (by rw [readUN_congr (fun _ _ => hmem_d1 _)]; exact hD_s3)
      (by rw [readUN_congr (fun _ _ => hmem_d1 _), hN_s3]; exact hNabs_lt)
      (by rw [readUN_congr (fun _ _ => hmem_d1 _), hN_s3, zero_mul, zero_add])
  -- Stage 5 (1341..1344): apply sign NOT if `x17 ≠ 0` and return!
  obtain ⟨sf1, rf1, hpcf1, huf1⟩ := exec_addi (regions := regions) hpc4 (by decide) dec_1240
  obtain ⟨sf2, rf2, hpcf2, hrgf2, hmef2⟩ := exec_beq (regions := regions) (tgtIdx := 1243) hpcf1 (by decide) dec_1241 (by decide)
  have hq_nat_lt : Nabs / DNat < 2 ^ 15 := by
    have : Nabs < DNat * 2 ^ 15 := hNabs_lt
    exact Nat.div_lt_of_lt_mul (by linarith)
  have hmem_all : MemOnlySlots s0 [aSlot, tmpSlot] s s4 :=
    (((MemOnlySlots.of_slot (by simp) hmem1).trans (MemOnlySlots.of_slot (by simp) hmem2)).trans
      (MemOnlySlots.of_slot (by simp) hmem3)).trans hmem4
  have hreg_all : LeafRegsPreserved s s4 := hreg1.trans (hreg2.trans (hreg3.trans hreg4))
  by_cases hneg : NVal < 0
  · rw [if_neg (by rw [huf1.get_ne (by decide), hx174, if_pos hneg, show sf1.getReg .x0 = 0#64 from rfl]; decide)] at hpcf2
    obtain ⟨sf3, rf3, hpcf3, huf3⟩ := exec_xori (regions := regions) hpcf2 (by decide) dec_1242
    obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret hpcf3 (by decide) hret dec_1243
      (by rw [huf3.get_ne (by decide), hrgf2 .x1, huf1.get_ne (by decide), hra4])
    refine ⟨fin, (r1.thenDo r2 |>.thenDo r3 |>.thenDo rd0 |>.thenDo rd1 |>.thenDo r4 |>.thenDo rf1 |>.thenDo rf2 |>.thenDo rf3 |>.thenDo rret).mono (by omega) (by omega),
      hpcF, (((hreg_all.of_regUpdate huf1 rfl).of_regEq hrgf2).of_regUpdate huf3 rfl).of_regEq hrgF,
      (((hmem_all.of_memEq huf1.2).of_memEq hmef2).of_memEq huf3.2).of_memEq hmeF, ?_⟩
    rw [hrgF .x10, huf3.get_eq (by decide), hrgf2 .x10, huf1.get_eq (by decide), hx164,
        show word (Nabs / DNat) + signExtend12 (0#12) = word (Nabs / DNat) from add_sext_zero _,
        word_xor_neg_one_ofInt (by omega)]
    apply congrArg (BitVec.ofInt 64)
    unfold rdivInt
    have htrick := int_ediv_neg_not_trick NVal (2 * bVal) hneg (by omega)
    have hNabs_neg : Nabs = (-NVal - 1).toNat := by dsimp only [Nabs]; rw [if_pos hneg]
    rw [hNabs_neg]
    have hD_eq : DNat = (2 * bVal).toNat := rfl
    rw [hD_eq]
    change -(↑((-NVal - 1).toNat / (2 * bVal).toNat) : Int) - 1 = NVal / (2 * bVal)
    rw [htrick]; ring
  · rw [if_pos (by rw [huf1.get_ne (by decide), hx174, if_neg hneg, show sf1.getReg .x0 = 0#64 from rfl])] at hpcf2
    obtain ⟨fin, rret, hpcF, hrgF, hmeF⟩ := exec_jalr_ret hpcf2 (by decide) hret dec_1243
      (by rw [hrgf2 .x1, huf1.get_ne (by decide), hra4])
    refine ⟨fin, (r1.thenDo r2 |>.thenDo r3 |>.thenDo rd0 |>.thenDo rd1 |>.thenDo r4 |>.thenDo rf1 |>.thenDo rf2 |>.thenDo rret).mono (by omega) (by omega),
      hpcF, ((hreg_all.of_regUpdate huf1 rfl).of_regEq hrgf2).of_regEq hrgF,
      ((hmem_all.of_memEq huf1.2).of_memEq hmef2).of_memEq hmeF, ?_⟩
    rw [hrgF .x10, hrgf2 .x10, huf1.get_eq (by decide), hx164,
        show word (Nabs / DNat) + signExtend12 (0#12) = word (Nabs / DNat) from add_sext_zero _]
    have hq_eq : ((Nabs / DNat : Nat) : Int) = rdivInt aVal bVal := by
      unfold rdivInt
      have hNabs_nn : Nabs = NVal.toNat := by dsimp only [Nabs]; rw [if_neg hneg]
      rw [hNabs_nn]
      have h1 : (NVal.toNat : Int) = NVal := Int.toNat_of_nonneg (by omega)
      have h2 : (DNat : Int) = 2 * bVal := hDNat_eq
      change ((NVal.toNat / DNat : Nat) : Int) = NVal / (2 * bVal)
      rw [← h1, ← h2]
      exact Int.natCast_ediv NVal.toNat DNat
    rw [← hq_eq]; rfl

end HermiteSVP.LLL12
