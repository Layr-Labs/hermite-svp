import Challenge

namespace HermiteSVP.Arith

open RiscvZkvm.Rv64

/-- Exact integer value of a 128-bit pair: unsigned low word and signed high word. -/
def val128 (lo hi : BitVec 64) : ℤ := (lo.toNat : ℤ) + 2 ^ 64 * hi.toInt

theorem toInt_cases (x : BitVec 64) :
    (x.toNat < 2 ^ 63 ∧ x.toInt = (x.toNat : ℤ)) ∨
    (2 ^ 63 ≤ x.toNat ∧ x.toInt = (x.toNat : ℤ) - 2 ^ 64) := by
  have h := x.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs with c
  · left; exact ⟨by omega, rfl⟩
  · right; refine ⟨by omega, ?_⟩
    omega

theorem ofInt_toNat (n : Nat) (P : ℤ) : ((BitVec.ofInt n P).toNat : ℤ) = P % 2 ^ n := by
  rw [BitVec.toNat_ofInt]
  have : 0 ≤ P % ((2 ^ n : ℕ) : ℤ) := Int.emod_nonneg _ (by positivity)
  push_cast at this ⊢
  omega

theorem mulh_rep (a b : BitVec 64) :
    val128 (a * b) (rv64_mulh a b) = a.toInt * b.toInt := by
  have ha := BitVec.le_toInt a
  have ha' := BitVec.toInt_lt (x := a)
  have hb := BitVec.le_toInt b
  have hb' := BitVec.toInt_lt (x := b)
  norm_num at ha ha' hb hb'
  have hP : |a.toInt * b.toInt| ≤ 2 ^ 126 := by
    rw [abs_mul]
    have h1 : |a.toInt| ≤ 2 ^ 63 := abs_le.mpr ⟨by omega, by omega⟩
    have h2 : |b.toInt| ≤ 2 ^ 63 := abs_le.mpr ⟨by omega, by omega⟩
    calc |a.toInt| * |b.toInt| ≤ 2 ^ 63 * 2 ^ 63 :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 2 ^ 126 := by norm_num
  have hP' := abs_le.mp hP
  have e128 (x : BitVec 64) (h1 : -2 ^ 63 ≤ x.toInt) (h2 : x.toInt < 2 ^ 63) :
      x.signExtend 128 = BitVec.ofInt 128 x.toInt := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt,
      Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)]
  have e64 : a * b = BitVec.ofInt 64 (a.toInt * b.toInt) := by
    rw [BitVec.ofInt_mul]; simp
  generalize hp : a.toInt * b.toInt = P at hP' e64
  unfold val128 rv64_mulh
  simp only []
  rw [e128 a (by omega) (by omega), e128 b (by omega) (by omega), ← BitVec.ofInt_mul, hp]
  have hN := ofInt_toNat 128 P
  have hL := ofInt_toNat 64 P
  have hw : (BitVec.truncate 64 (BitVec.ofInt 128 P >>> 64)).toNat =
      ((BitVec.ofInt 128 P).toNat / 2 ^ 64) % 2 ^ 64 := by
    simp [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [e64]
  rcases toInt_cases (BitVec.truncate 64 (BitVec.ofInt 128 P >>> 64)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · rw [hw] at h1 h2
    rw [h2]
    omega

theorem val128_hi_bound (lo hi : BitVec 64) (B : ℤ) (h : |val128 lo hi| ≤ B) :
    hi.toInt ≤ B / 2 ^ 64 + 1 ∧ -(B / 2 ^ 64 + 1) ≤ hi.toInt := by
  unfold val128 at h
  have := lo.isLt
  have h' := abs_le.mp h
  constructor <;> omega

theorem toInt_add_small (x y : BitVec 64) (hx : -2 ^ 61 ≤ x.toInt ∧ x.toInt ≤ 2 ^ 61)
    (hy : -2 ^ 61 ≤ y.toInt ∧ y.toInt ≤ 2 ^ 61) : (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]
  exact Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)

/-- Adding two 128-bit values with the carry computed by `sltu`. -/
theorem add_carry (l1 h1 l2 h2 : BitVec 64)
    (hb1 : |val128 l1 h1| ≤ 2 ^ 80) (hb2 : |val128 l2 h2| ≤ 2 ^ 80) :
    val128 (l1 + l2) (h1 + h2 + (if BitVec.ult (l1 + l2) l2 then 1 else 0)) =
      val128 l1 h1 + val128 l2 h2 := by
  have e1 := val128_hi_bound _ _ _ hb1
  have e2 := val128_hi_bound _ _ _ hb2
  norm_num at e1 e2
  have hl1 := l1.isLt
  have hl2 := l2.isLt
  have hsum : (l1 + l2).toNat = (l1.toNat + l2.toNat) % 2 ^ 64 := BitVec.toNat_add _ _
  have hh : (h1 + h2).toInt = h1.toInt + h2.toInt :=
    toInt_add_small _ _ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  unfold val128
  by_cases hc : BitVec.ult (l1 + l2) l2 = true
  · rw [ite_eq_left hc]
    have hlt := BitVec.ult_iff_toNat_lt.mp hc
    have h1' : (h1 + h2 + 1).toInt = h1.toInt + h2.toInt + 1 := by
      rw [toInt_add_small _ _ (by rw [hh]; omega) (by decide), hh]
      rfl
    rw [h1']
    omega
  · rw [ite_eq_right hc]
    have hge : ¬ (l1 + l2).toNat < l2.toNat := fun h => hc (BitVec.ult_iff_toNat_lt.mpr h)
    have h1' : (h1 + h2 + 0).toInt = h1.toInt + h2.toInt := by
      simpa using hh
    rw [h1']
    omega


/-! ### The 4x4 determinant program, word level -/

def minor (a b c d : BitVec 64) : BitVec 64 := a * b - c * d

def accStep (lo hi p q : BitVec 64) : BitVec 64 × BitVec 64 :=
  (lo + p * q,
    hi + rv64_mulh p q + (if BitVec.ult (lo + p * q) (p * q) then 1 else 0))

def det4Words (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : BitVec 64) :
    BitVec 64 × BitVec 64 :=
  let p01 := minor a00 a11 a01 a10
  let p02 := minor a02 a10 a00 a12
  let p03 := minor a00 a13 a03 a10
  let p12 := minor a01 a12 a02 a11
  let p13 := minor a03 a11 a01 a13
  let p23 := minor a02 a13 a03 a12
  let q23 := minor a22 a33 a23 a32
  let q13 := minor a21 a33 a23 a31
  let q12 := minor a21 a32 a22 a31
  let q03 := minor a20 a33 a23 a30
  let q02 := minor a20 a32 a22 a30
  let q01 := minor a20 a31 a21 a30
  let t2 := accStep (p01 * q23) (rv64_mulh p01 q23) p02 q13
  let t3 := accStep t2.1 t2.2 p03 q12
  let t4 := accStep t3.1 t3.2 p12 q03
  let t5 := accStep t4.1 t4.2 p13 q02
  accStep t5.1 t5.2 p23 q01

def det3Word (a00 a01 a02 a10 a11 a12 a20 a21 a22 : BitVec 64) : BitVec 64 :=
  a00 * minor a11 a22 a12 a21 + a01 * minor a12 a20 a10 a22 + a02 * minor a10 a21 a11 a20

theorem minor_ofInt (a b c d : ℤ) :
    minor (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) (BitVec.ofInt 64 c) (BitVec.ofInt 64 d) =
      BitVec.ofInt 64 (a * b - c * d) := by
  unfold minor
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_mul,
    BitVec.ofInt_mul]
  exact BitVec.sub_eq_add_neg _ _

theorem toInt_ofInt_small (z : ℤ) (h : |z| ≤ 2 ^ 62) : (BitVec.ofInt 64 z).toInt = z := by
  have := abs_le.mp h
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

theorem minor_bound (a b c d : ℤ) (ha : |a| ≤ 131071) (hb : |b| ≤ 131071)
    (hc : |c| ≤ 131071) (hd : |d| ≤ 131071) : |a * b - c * d| ≤ 2 ^ 36 := by
  have h1 : |a * b| ≤ 131071 * 131071 := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (by norm_num)
  have h2 : |c * d| ≤ 131071 * 131071 := by
    rw [abs_mul]; exact mul_le_mul hc hd (abs_nonneg _) (by norm_num)
  calc |a * b - c * d| ≤ |a * b| + |c * d| := abs_sub _ _
    _ ≤ 131071 * 131071 + 131071 * 131071 := add_le_add h1 h2
    _ ≤ 2 ^ 36 := by norm_num

theorem accStep_rep (lo hi : BitVec 64) (P Q : ℤ) (hP : |P| ≤ 2 ^ 36) (hQ : |Q| ≤ 2 ^ 36)
    (hv : |val128 lo hi| ≤ 2 ^ 80) :
    val128 (accStep lo hi (BitVec.ofInt 64 P) (BitVec.ofInt 64 Q)).1
      (accStep lo hi (BitVec.ofInt 64 P) (BitVec.ofInt 64 Q)).2 = val128 lo hi + P * Q := by
  have hPQ : |P * Q| ≤ 2 ^ 72 := by
    rw [abs_mul]
    calc |P| * |Q| ≤ 2 ^ 36 * 2 ^ 36 := mul_le_mul hP hQ (abs_nonneg _) (by positivity)
      _ = 2 ^ 72 := by norm_num
  have hm := mulh_rep (BitVec.ofInt 64 P) (BitVec.ofInt 64 Q)
  rw [toInt_ofInt_small P (by have : (2:ℤ) ^ 36 ≤ 2 ^ 62 := by norm_num
                              linarith),
    toInt_ofInt_small Q (by have : (2:ℤ) ^ 36 ≤ 2 ^ 62 := by norm_num
                            linarith)] at hm
  have hb2 : |val128 (BitVec.ofInt 64 P * BitVec.ofInt 64 Q) (rv64_mulh (BitVec.ofInt 64 P) (BitVec.ofInt 64 Q))| ≤ 2 ^ 80 := by
    rw [hm]
    have : (2 : ℤ) ^ 72 ≤ 2 ^ 80 := by norm_num
    linarith
  have := add_carry lo hi (BitVec.ofInt 64 P * BitVec.ofInt 64 Q)
    (rv64_mulh (BitVec.ofInt 64 P) (BitVec.ofInt 64 Q)) hv hb2
  unfold accStep
  rw [this, hm]

theorem chain_rep (P1 Q1 P2 Q2 P3 Q3 P4 Q4 P5 Q5 P6 Q6 : ℤ)
    (h1 : |P1| ≤ 2 ^ 36) (g1 : |Q1| ≤ 2 ^ 36) (h2 : |P2| ≤ 2 ^ 36) (g2 : |Q2| ≤ 2 ^ 36)
    (h3 : |P3| ≤ 2 ^ 36) (g3 : |Q3| ≤ 2 ^ 36) (h4 : |P4| ≤ 2 ^ 36) (g4 : |Q4| ≤ 2 ^ 36)
    (h5 : |P5| ≤ 2 ^ 36) (g5 : |Q5| ≤ 2 ^ 36) (h6 : |P6| ≤ 2 ^ 36) (g6 : |Q6| ≤ 2 ^ 36) :
    let t2 := accStep (BitVec.ofInt 64 P1 * BitVec.ofInt 64 Q1)
      (rv64_mulh (BitVec.ofInt 64 P1) (BitVec.ofInt 64 Q1)) (BitVec.ofInt 64 P2) (BitVec.ofInt 64 Q2)
    let t3 := accStep t2.1 t2.2 (BitVec.ofInt 64 P3) (BitVec.ofInt 64 Q3)
    let t4 := accStep t3.1 t3.2 (BitVec.ofInt 64 P4) (BitVec.ofInt 64 Q4)
    let t5 := accStep t4.1 t4.2 (BitVec.ofInt 64 P5) (BitVec.ofInt 64 Q5)
    let t6 := accStep t5.1 t5.2 (BitVec.ofInt 64 P6) (BitVec.ofInt 64 Q6)
    val128 t6.1 t6.2 = P1 * Q1 + P2 * Q2 + P3 * Q3 + P4 * Q4 + P5 * Q5 + P6 * Q6 := by
  intro t2 t3 t4 t5 t6
  have pq (P Q : ℤ) (hP : |P| ≤ 2 ^ 36) (hQ : |Q| ≤ 2 ^ 36) : |P * Q| ≤ 2 ^ 72 := by
    rw [abs_mul]
    calc |P| * |Q| ≤ 2 ^ 36 * 2 ^ 36 := mul_le_mul hP hQ (abs_nonneg _) (by positivity)
      _ = 2 ^ 72 := by norm_num
  have b1 := pq _ _ h1 g1
  have b2 := pq _ _ h2 g2
  have b3 := pq _ _ h3 g3
  have b4 := pq _ _ h4 g4
  have b5 := pq _ _ h5 g5
  have b6 := pq _ _ h6 g6
  have e1 : val128 (BitVec.ofInt 64 P1 * BitVec.ofInt 64 Q1)
      (rv64_mulh (BitVec.ofInt 64 P1) (BitVec.ofInt 64 Q1)) = P1 * Q1 := by
    rw [mulh_rep, toInt_ofInt_small P1 (by have : (2:ℤ) ^ 36 ≤ 2 ^ 62 := by norm_num
                                           linarith),
      toInt_ofInt_small Q1 (by have : (2:ℤ) ^ 36 ≤ 2 ^ 62 := by norm_num
                               linarith)]
  have s1 : |P1 * Q1| ≤ 2 ^ 80 := by
    have : (2 : ℤ) ^ 72 ≤ 2 ^ 80 := by norm_num
    linarith
  have e2 : val128 t2.1 t2.2 = P1 * Q1 + P2 * Q2 := by
    have := accStep_rep _ _ P2 Q2 h2 g2 (by rw [e1]; exact s1)
    rw [e1] at this; exact this
  have s2 : |P1 * Q1 + P2 * Q2| ≤ 2 ^ 80 := by
    have := abs_add_le (P1 * Q1) (P2 * Q2)
    have : (2 : ℤ) ^ 72 + 2 ^ 72 ≤ 2 ^ 80 := by norm_num
    linarith
  have e3 : val128 t3.1 t3.2 = P1 * Q1 + P2 * Q2 + P3 * Q3 := by
    have := accStep_rep t2.1 t2.2 P3 Q3 h3 g3 (by rw [e2]; exact s2)
    rw [e2] at this; exact this
  have s3 : |P1 * Q1 + P2 * Q2 + P3 * Q3| ≤ 2 ^ 80 := by
    have := abs_add_le (P1 * Q1 + P2 * Q2) (P3 * Q3)
    have := abs_add_le (P1 * Q1) (P2 * Q2)
    have : (2 : ℤ) ^ 72 + 2 ^ 72 + 2 ^ 72 ≤ 2 ^ 80 := by norm_num
    linarith
  have e4 : val128 t4.1 t4.2 = P1 * Q1 + P2 * Q2 + P3 * Q3 + P4 * Q4 := by
    have := accStep_rep t3.1 t3.2 P4 Q4 h4 g4 (by rw [e3]; exact s3)
    rw [e3] at this; exact this
  have s4 : |P1 * Q1 + P2 * Q2 + P3 * Q3 + P4 * Q4| ≤ 2 ^ 80 := by
    have := abs_add_le (P1 * Q1 + P2 * Q2 + P3 * Q3) (P4 * Q4)
    have := abs_add_le (P1 * Q1 + P2 * Q2) (P3 * Q3)
    have := abs_add_le (P1 * Q1) (P2 * Q2)
    have : (2 : ℤ) ^ 72 + 2 ^ 72 + 2 ^ 72 + 2 ^ 72 ≤ 2 ^ 80 := by norm_num
    linarith
  have e5 : val128 t5.1 t5.2 = P1 * Q1 + P2 * Q2 + P3 * Q3 + P4 * Q4 + P5 * Q5 := by
    have := accStep_rep t4.1 t4.2 P5 Q5 h5 g5 (by rw [e4]; exact s4)
    rw [e4] at this; exact this
  have s5 : |P1 * Q1 + P2 * Q2 + P3 * Q3 + P4 * Q4 + P5 * Q5| ≤ 2 ^ 80 := by
    have := abs_add_le (P1 * Q1 + P2 * Q2 + P3 * Q3 + P4 * Q4) (P5 * Q5)
    have := abs_add_le (P1 * Q1 + P2 * Q2 + P3 * Q3) (P4 * Q4)
    have := abs_add_le (P1 * Q1 + P2 * Q2) (P3 * Q3)
    have := abs_add_le (P1 * Q1) (P2 * Q2)
    have : (2 : ℤ) ^ 72 + 2 ^ 72 + 2 ^ 72 + 2 ^ 72 + 2 ^ 72 ≤ 2 ^ 80 := by norm_num
    linarith
  have := accStep_rep t5.1 t5.2 P6 Q6 h6 g6 (by rw [e5]; exact s5)
  rw [e5] at this; exact this

def det4Int (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : ℤ) : ℤ :=
  (a00 * a11 - a01 * a10) * (a22 * a33 - a23 * a32) +
  (a02 * a10 - a00 * a12) * (a21 * a33 - a23 * a31) +
  (a00 * a13 - a03 * a10) * (a21 * a32 - a22 * a31) +
  (a01 * a12 - a02 * a11) * (a20 * a33 - a23 * a30) +
  (a03 * a11 - a01 * a13) * (a20 * a32 - a22 * a30) +
  (a02 * a13 - a03 * a12) * (a20 * a31 - a21 * a30)

theorem det4Words_rep (A : Fin 4 → Fin 4 → ℤ) (hA : ∀ i j, |A i j| ≤ 131071) :
    let r := det4Words (BitVec.ofInt 64 (A 0 0)) (BitVec.ofInt 64 (A 0 1))
      (BitVec.ofInt 64 (A 0 2)) (BitVec.ofInt 64 (A 0 3)) (BitVec.ofInt 64 (A 1 0))
      (BitVec.ofInt 64 (A 1 1)) (BitVec.ofInt 64 (A 1 2)) (BitVec.ofInt 64 (A 1 3))
      (BitVec.ofInt 64 (A 2 0)) (BitVec.ofInt 64 (A 2 1)) (BitVec.ofInt 64 (A 2 2))
      (BitVec.ofInt 64 (A 2 3)) (BitVec.ofInt 64 (A 3 0)) (BitVec.ofInt 64 (A 3 1))
      (BitVec.ofInt 64 (A 3 2)) (BitVec.ofInt 64 (A 3 3))
    val128 r.1 r.2 = det4Int (A 0 0) (A 0 1) (A 0 2) (A 0 3) (A 1 0) (A 1 1) (A 1 2) (A 1 3)
      (A 2 0) (A 2 1) (A 2 2) (A 2 3) (A 3 0) (A 3 1) (A 3 2) (A 3 3) := by
  intro r
  have m (i j k l m n o p : Fin 4) : |A i j * A k l - A m n * A o p| ≤ 2 ^ 36 :=
    minor_bound _ _ _ _ (hA i j) (hA k l) (hA m n) (hA o p)
  unfold r det4Words
  simp only [minor_ofInt]
  have := chain_rep (A 0 0 * A 1 1 - A 0 1 * A 1 0) (A 2 2 * A 3 3 - A 2 3 * A 3 2)
    (A 0 2 * A 1 0 - A 0 0 * A 1 2) (A 2 1 * A 3 3 - A 2 3 * A 3 1)
    (A 0 0 * A 1 3 - A 0 3 * A 1 0) (A 2 1 * A 3 2 - A 2 2 * A 3 1)
    (A 0 1 * A 1 2 - A 0 2 * A 1 1) (A 2 0 * A 3 3 - A 2 3 * A 3 0)
    (A 0 3 * A 1 1 - A 0 1 * A 1 3) (A 2 0 * A 3 2 - A 2 2 * A 3 0)
    (A 0 2 * A 1 3 - A 0 3 * A 1 2) (A 2 0 * A 3 1 - A 2 1 * A 3 0)
    (m _ _ _ _ _ _ _ _) (m _ _ _ _ _ _ _ _) (m _ _ _ _ _ _ _ _) (m _ _ _ _ _ _ _ _)
    (m _ _ _ _ _ _ _ _) (m _ _ _ _ _ _ _ _) (m _ _ _ _ _ _ _ _) (m _ _ _ _ _ _ _ _)
    (m _ _ _ _ _ _ _ _) (m _ _ _ _ _ _ _ _) (m _ _ _ _ _ _ _ _) (m _ _ _ _ _ _ _ _)
  simp only [] at this
  rw [this]
  unfold det4Int
  ring

theorem det4_expand (B : Matrix (Fin 4) (Fin 4) ℤ) :
    B.det = det4Int (B 0 0) (B 0 1) (B 0 2) (B 0 3) (B 1 0) (B 1 1) (B 1 2) (B 1 3)
      (B 2 0) (B 2 1) (B 2 2) (B 2 3) (B 3 0) (B 3 1) (B 3 2) (B 3 3) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, det4Int]
  ring

/-! ### Tests on the accumulated value -/

theorem exact_test (lo hi : BitVec 64) (D : ℤ) (hv : val128 lo hi = D) :
    (BitVec.sshiftRight lo 63 = hi → D = lo.toInt) ∧
      (BitVec.sshiftRight lo 63 ≠ hi → 2 ^ 63 ≤ |D|) := by
  have hs : (BitVec.sshiftRight lo 63).toInt = lo.toInt / 2 ^ 63 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    norm_num
  have hlo := lo.toInt_eq_toNat_cond
  unfold val128 at hv
  have hl := lo.isLt
  rcases toInt_cases lo with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · constructor
    · intro h
      have := congrArg BitVec.toInt h
      rw [hs] at this
      omega
    · intro h
      have hne : hi.toInt ≠ lo.toInt / 2 ^ 63 := fun e => h (BitVec.toInt_inj.mp (hs.trans e.symm))
      rw [abs_eq_max_neg]
      omega
  · constructor
    · intro h
      have := congrArg BitVec.toInt h
      rw [hs] at this
      omega
    · intro h
      have hne : hi.toInt ≠ lo.toInt / 2 ^ 63 := fun e => h (BitVec.toInt_inj.mp (hs.trans e.symm))
      rw [abs_eq_max_neg]
      omega

theorem small_iff (lo : BitVec 64) :
    BitVec.ult (BitVec.sshiftRight lo 18 + 1) 2 = true ↔
      (-2 ^ 18 ≤ lo.toInt ∧ lo.toInt < 2 ^ 18) := by
  have hs : (BitVec.sshiftRight lo 18).toInt = lo.toInt / 2 ^ 18 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    norm_num
  have hb := BitVec.le_toInt lo
  have hb' := BitVec.toInt_lt (x := lo)
  norm_num at hb hb'
  rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_add]
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  have h2 : (2 : BitVec 64).toNat = 2 := rfl
  rw [h1, h2]
  rcases toInt_cases (BitVec.sshiftRight lo 18) with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
  · have := (BitVec.sshiftRight lo 18).isLt
    omega

end HermiteSVP.Arith
