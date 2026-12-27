import Submission.Rank4Steps

namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0

/-- Unsigned integer represented by the two machine words (high, low). -/
def wideNat (hi lo : Word) : Nat := hi.toNat * 2^64 + lo.toNat

theorem wideNat_lt (hi lo : Word) : wideNat hi lo < 2^128 := by
  have hh := hi.isLt
  have hl := lo.isLt
  unfold wideNat
  omega

/-- The two-word logical shift used by the scaling loop is division by 256. -/
theorem wide_shift8 (hi lo : Word) :
    wideNat (hi >>> 8) ((lo >>> 8) ||| (hi <<< 56)) = wideNat hi lo / 256 := by
  have hl := lo.isLt
  unfold wideNat
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hmod : hi.toNat * 2^56 % 2^64 = 2^56 * (hi.toNat % 256) := by omega
  rw [hmod, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega : lo.toNat / 2^8 < 2^56)]
  omega

/-- The exact zero-test in the loop is equivalent to both operands fitting 62 bits. -/
theorem scale_test_iff (nh nl dh dl : Word) :
    (((nl ||| dl) >>> 62) ||| (nh ||| dh)) = 0#64 ↔
      wideNat nh nl < 2^62 ∧ wideNat dh dl < 2^62 := by
  rw [BitVec.ushiftRight_or_distrib]
  rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff]
  have shift_zero (w : Word) : w >>> 62 = 0#64 ↔ w.toNat < 2^62 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp
  rw [shift_zero, shift_zero]
  have zero_iff (hi lo : Word) : wideNat hi lo < 2^62 ↔ hi = 0#64 ∧ lo.toNat < 2^62 := by
    rw [← BitVec.toNat_inj]
    simp only [BitVec.toNat_zero, wideNat]
    omega
  rw [zero_iff, zero_iff]
  exact ⟨fun ⟨⟨a,b⟩,⟨c,d⟩⟩ => ⟨⟨c,a⟩,⟨d,b⟩⟩, fun ⟨⟨c,a⟩,⟨d,b⟩⟩ => ⟨⟨a,b⟩,⟨c,d⟩⟩⟩

theorem wide_sign (hi lo : Word) :
    hi.slt 0#64 = decide (2^127 ≤ wideNat hi lo) := by
  rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_decide]
  have hl := lo.isLt
  have he : (2^(64-1) ≤ hi.toNat) ↔ (2^127 ≤ wideNat hi lo) := by
    unfold wideNat
    omega
  by_cases hh : 2^127 ≤ wideNat hi lo
  · rw [decide_eq_true (he.mpr hh), decide_eq_true hh]
  · rw [decide_eq_false (fun h => hh (he.mp h)), decide_eq_false hh]

end HermiteSVP.Rank4Research
