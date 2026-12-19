import Submission.Program

namespace HermiteSVP.FirstColumn

open Riscv RiscvCandidate RiscvZkvm.Rv64

private theorem ceil_div_four_le {p : Nat} (hp : p ≤ 512) : p ⌈/⌉ 4 ≤ 128 :=
  (ceilDiv_le_iff_le_mul (by decide : 0 < 4)).2 (by omega)

private theorem ceil_div_four_pos {p : Nat} (hp : 0 < p) : 0 < p ⌈/⌉ 4 := by
  have h := le_smul_ceilDiv (a := 4) (b := p) (by decide)
  by_contra! z
  have z' : p ⌈/⌉ 4 = 0 := Nat.eq_zero_of_le_zero z
  rw [z'] at h
  simp at h
  omega

theorem entryBits_le {p : Nat} (hp : p ≤ 512) : riscvDimensionEntryBits p ≤ 144 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h := ceil_div_four_le hp
  omega

theorem entryBits_ge {p : Nat} (hp : 0 < p) : 17 ≤ riscvDimensionEntryBits p := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  have h := ceil_div_four_pos hp
  omega

theorem inputLimbs_le {p : Nat} (hp : p ≤ 512) : inputLimbs p ≤ 3 := by
  apply (ceilDiv_le_iff_le_mul (by decide : 0 < WORD_BITS)).2
  have h := entryBits_le hp
  simp only [WORD_BITS, SIGN_BIT_COUNT]
  omega

theorem inputLimbs_pos {p : Nat} (hp : 0 < p) : 0 < inputLimbs p := by
  have h := le_smul_ceilDiv (a := WORD_BITS)
    (b := riscvDimensionEntryBits p + SIGN_BIT_COUNT) (by decide)
  have hbits := entryBits_ge hp
  by_contra! z
  have z' : (riscvDimensionEntryBits p + SIGN_BIT_COUNT) ⌈/⌉ WORD_BITS = 0 :=
    Nat.eq_zero_of_le_zero z
  rw [z'] at h
  simp at h
  omega

theorem outputLimbs_eq (p : Nat) :
    outputLimbs p (2^149) 1 = (riscvDimensionEntryBits p + 161) ⌈/⌉ 64 := by
  unfold outputLimbs
  have hlog : (2^149).log2 = 149 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_pow (by decide) 149
  simp only [ceilDiv_one]
  rw [hlog]
  simp only [OUTPUT_DIMENSION_BITS, SIGN_BIT_COUNT, WORD_BITS]

theorem outputLimbs_le {p : Nat} (hp : p ≤ 512) : outputLimbs p (2^149) 1 ≤ 5 := by
  rw [outputLimbs_eq]
  apply (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2
  have h := entryBits_le hp
  omega

theorem inputLimbs_le_outputLimbs (p : Nat) : inputLimbs p ≤ outputLimbs p (2^149) 1 := by
  rw [outputLimbs_eq]
  apply (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2
  have h := le_smul_ceilDiv (a := 64) (b := riscvDimensionEntryBits p + 161) (by decide)
  simp only [smul_eq_mul] at h
  simp only [inputLimbs, WORD_BITS, SIGN_BIT_COUNT]
  omega

end HermiteSVP.FirstColumn
