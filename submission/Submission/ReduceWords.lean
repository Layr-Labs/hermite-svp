import Submission.ReduceMath

namespace HermiteSVP.PlanarReduction

open RiscvZkvm.Rv64

abbrev w (z : Int) := BitVec.ofInt 64 z

def absWord (x : Word) := (x ^^^ x.sshiftRight 63) - x.sshiftRight 63

def nearestWord (u s : Word) :=
  let mask := (u ^^^ s).sshiftRight 63
  let m := absWord s
  let k := rv64_divu (absWord u + (m >>> 1)) m
  (k ^^^ mask) - mask

private theorem exact_signed (x : Int) (hx : |x| < 2^63) : (w x).toInt = x := by
  obtain ⟨lo,hi⟩ := abs_lt.mp hx
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

private theorem mask_signed (x : Int) (hx : |x| < 2^63) :
    (w x).sshiftRight 63 = if x < 0 then -1 else 0 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, exact_signed x hx, Int.shiftRight_eq_div_pow]
  obtain ⟨lo,hi⟩ := abs_lt.mp hx
  split
  · change x / 9223372036854775808 = -1; omega
  · change x / 9223372036854775808 = 0; omega

private theorem negate_with_mask (x : Word) : (x ^^^ (-1 : Word)) - (-1 : Word) = -x := by
  rw [show (-1 : Word) = BitVec.allOnes 64 by rfl, BitVec.xor_allOnes, BitVec.not_eq_neg_add]
  change -x - 1 - (-1) = -x
  rw [BitVec.sub_neg, BitVec.sub_add_cancel]

/-- The three integer instructions give the exact magnitude of each signed coordinate. -/
theorem absWord_spec (x : Int) (hx : |x| < 2^63) : absWord (w x) = w |x| := by
  rw [absWord, mask_signed _ hx]
  split
  · rename_i neg
    rw [negate_with_mask, abs_of_neg neg]; exact BitVec.ofInt_neg.symm
  · rename_i pos
    rw [abs_of_nonneg (by omega : 0 ≤ x)]; simp

private theorem unsigned_nat (x : Int) (low : 0 ≤ x) (high : x < 2^64) :
    (w x).toNat = x.toNat := by
  rw [BitVec.toNat_ofInt]; change (x % (2^64 : Int)).toNat = _; rw [Int.emod_eq_of_lt low high]

theorem ult_word_iff (x y : Int) (hx : 0 ≤ x) (hxl : x < 2^64) (hy : 0 ≤ y) (hyl : y < 2^64) :
    (w x).ult (w y) = true ↔ x < y := by
  simp only [BitVec.ult, unsigned_nat _ hx hxl, unsigned_nat _ hy hyl, decide_eq_true_eq]; omega

private theorem halved (m : Int) (hm : 0 ≤ m) (hmax : m < 2^64) :
    w m >>> 1 = w (m / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, unsigned_nat _ hm hmax,
    unsigned_nat _ (by omega) (by omega)]
  omega

private theorem udiv_exact (p q : Int) (hp : 0 ≤ p) (hpmax : p < 2^64) (hq : 0 < q) (hqmax : q < 2^64) :
    rv64_divu (w p) (w q) = w (p / q) := by
  have hqW : w q ≠ 0 := by intro e; have h := congrArg BitVec.toNat e; rw [unsigned_nat _ (by omega) hqmax] at h; simp at h; omega
  have hquot : 0 ≤ p / q := Int.ediv_nonneg hp hq.le
  have hquotmax : p / q < 2^64 := (Int.ediv_le_self (by omega) hp).trans_lt hpmax
  rw [rv64_divu, if_neg (by simpa using hqW)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, unsigned_nat _ hp hpmax, unsigned_nat _ hq.le hqmax,
    unsigned_nat _ hquot hquotmax]
  lift p to Nat using hp; lift q to Nat using hq.le; rfl

/-- DIVU after adding half the positive denominator implements nearest-integer division. -/
theorem nearestWord_spec (u s : Int) (hu : |u| < 2^32) (hs : |s| < 2^32) (hne : s ≠ 0) :
    nearestWord (w u) (w s) = w (nearest u s) := by
  have hu' : |u| < 2^63 := by omega
  have hs' : |s| < 2^63 := by omega
  have hp := abs_nonneg u
  have hq := abs_pos.mpr hne
  have mask : ((w u) ^^^ (w s)).sshiftRight 63 =
      ((w u).sshiftRight 63 ^^^ (w s).sshiftRight 63) := BitVec.sshiftRight_xor_distrib ..
  rw [nearestWord, absWord_spec _ hu', absWord_spec _ hs', halved _ hq.le (by omega),
    ← BitVec.ofInt_add, udiv_exact _ _ (by omega) (by omega) hq (by omega), mask,
    mask_signed _ hu', mask_signed _ hs']
  unfold nearest
  by_cases a : u < 0 <;> by_cases b : s < 0 <;> simp [a,b,BitVec.ofInt_neg,w] <;> exact negate_with_mask _

/-- Comparing the unsigned multiples implements the shrink test, without overflow. -/
theorem shrinkWord_spec {B : Basis 2} {p q : Point} (v : Valid B p q) :
    (((w (magnitude q)) <<< 4) + w (magnitude q)).ult
      ((((w (magnitude (remainder p q))) <<< 3) + w (magnitude (remainder p q))) <<< 1) = true ↔ ¬ Shrinks p q := by
  have sh4 (z : Int) : w z <<< 4 = w (z*16) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]; exact (BitVec.ofInt_mul z 16).symm
  have sh3 (z : Int) : w z <<< 3 = w (z*8) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]; exact (BitVec.ofInt_mul z 8).symm
  have sh1 (z : Int) : w z <<< 1 = w (z*2) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]; exact (BitVec.ofInt_mul z 2).symm
  have hq := magnitude_pos v
  have hqMax := v.q_bound
  have hrMax := remainder_bound v
  have hr : 0 ≤ magnitude (remainder p q) := (abs_nonneg _).trans (le_max_left _ _)
  rw [sh4, sh3, ← BitVec.ofInt_add, ← BitVec.ofInt_add, sh1,
    ult_word_iff _ _ (by omega) (by omega) (by omega) (by omega)]
  unfold Shrinks; omega

end HermiteSVP.PlanarReduction
