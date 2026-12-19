import Submission.Bounds

namespace HermiteSVP.FirstColumn

open Riscv RiscvCandidate RiscvZkvm.Rv64

theorem signedLimb_eq (x : Int) (n : Nat) :
    signedLimb x n = BitVec.ofInt 64 (x / (2:Int)^(64*n)) := by
  cases n with
  | zero => simp [signedLimb]
  | succ n => rfl

/-- The all-sign-bits word used above the most significant input limb. -/
def signFill (x : Int) : BitVec 64 := BitVec.ofInt 64 (if x < 0 then -1 else 0)

private theorem ediv_two_pow_eq_sign_of_bounds {q : Int} {n : Nat}
    (hlo : -(2:Int)^n ≤ q) (hhi : q < (2:Int)^n) : q / (2:Int)^n = if q < 0 then -1 else 0 := by
  split_ifs with hq
  · have hneg : q / (2:Int)^n < 0 := Int.ediv_neg_of_neg_of_pos hq (by positivity)
    have hge : -1 ≤ q / (2:Int)^n :=
      (Int.le_ediv_iff_mul_le (by positivity : (0:Int) < 2^n)).2 (by simpa using hlo)
    omega
  · exact Int.ediv_eq_zero_of_lt (by omega) hhi

private theorem ediv_two_pow_eq_sign {x : Int} {n : Nat} (h : |x| < (2:Int)^n) :
    x / (2:Int)^n = if x < 0 then -1 else 0 := by
  apply ediv_two_pow_eq_sign_of_bounds
  · exact (abs_lt.mp h).1.le
  · exact (abs_lt.mp h).2

/-- Above the input width, every signed limb is just the sign extension. -/
theorem signedLimb_high {x : Int} {iw u : Nat} (hiw : 0 < iw) (hu : iw ≤ u)
    (h : |x| < (2:Int)^(64*iw - 1)) : signedLimb x u = signFill x := by
  have hpow : (2:Int)^(64*iw - 1) ≤ 2^(64*u) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  have h' : |x| < (2:Int)^(64*u) := h.trans_le hpow
  cases u with
  | zero => omega
  | succ u =>
    simp only [signedLimb]
    rw [ediv_two_pow_eq_sign h']
    rfl

/-- The arithmetic shift of the most significant input limb produces exactly the
extension value used for all higher output limbs. -/
theorem sshift_top_sign {x : Int} {iw : Nat} (hiw : 0 < iw)
    (h : |x| < (2:Int)^(64*iw - 1)) :
    (signedLimb x (iw - 1)).sshiftRight 63 = signFill x := by
  have hd : (0:Int) < 2^(64*(iw-1)) := by positivity
  have hpow : (2:Int)^63 * 2^(64*(iw-1)) = 2^(64*iw - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hxlo := (abs_lt.mp h).1
  have hxhi := (abs_lt.mp h).2
  have hlo : -(2:Int)^63 ≤ x / 2^(64*(iw-1)) := by
    apply (Int.le_ediv_iff_mul_le hd).2
    rw [show -(2:Int)^63 * 2^(64*(iw-1)) = -(2^(64*iw - 1)) by rw [← hpow]; ring]
    omega
  have hhi : x / 2^(64*(iw-1)) < (2:Int)^63 := by
    apply (Int.ediv_lt_iff_lt_mul hd).2
    rw [hpow]
    omega
  have hqsign : (x / 2^(64*(iw-1)) < 0) ↔ (x < 0) := by
    constructor
    · intro hq
      by_contra hxn
      have hnonneg : 0 ≤ x / 2^(64*(iw-1)) := Int.ediv_nonneg (by omega) hd.le
      omega
    · intro hx
      exact Int.ediv_neg_of_neg_of_pos hx hd
  have htop : (signedLimb x (iw - 1)).toInt = x / 2^(64*(iw-1)) := by
    rw [signedLimb_eq]
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  rw [BitVec.sshiftRight_eq, htop, Int.shiftRight_eq_div_pow]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [ediv_two_pow_eq_sign_of_bounds hlo hhi]
  unfold signFill
  by_cases hx : x < 0
  · rw [if_pos (hqsign.mpr hx), if_pos hx]
  · rw [if_neg (fun hq => hx (hqsign.mp hq)), if_neg hx]

end HermiteSVP.FirstColumn
