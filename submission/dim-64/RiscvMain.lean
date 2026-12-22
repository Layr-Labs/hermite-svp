import DeterministicCertificate
import RiscvArtifact
import Submission.Copy64
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 64

def cycleBound : Nat := 456

def spaceBound : Nat := 272960

def gammaNumerator : Nat := 34359738360

def gammaDenominator : Nat := 1

private theorem image_eq : image = Copy64.image := by rfl

/-- One signed limb holds every basis entry at cutoff 64. -/
private theorem input_width {p : Nat} (pos : 0 < p) (hp : p ≤ 64) : inputLimbs p = 1 := by
  interval_cases p <;> decide

/-- The output slot is one limb for the coarse precisions and two above them. -/
private theorem output_width {p : Nat} (pos : 0 < p) (hp : p ≤ 64) :
    outputLimbs p gammaNumerator gammaDenominator = 1 ∨
      outputLimbs p gammaNumerator gammaDenominator = 2 := by
  unfold gammaNumerator gammaDenominator
  interval_cases p <;> decide

/-- A one-limb output slot forces a coarse precision, where the charged buffers
are tiny and the claimed space leaves ample scratch for the trailing sign store
of the final coordinate. -/
private theorem scratch_room {p k : Nat} (pos : 0 < k) (hk : k ≤ p) (hp : p ≤ 64)
    (one : outputLimbs p gammaNumerator gammaDenominator = 1) :
    64 + fixedSpaceBits p k Copy64.image gammaNumerator gammaDenominator ≤ spaceBound := by
  have small : p ≤ 8 := by
    by_contra big
    have bits : 19 ≤ riscvDimensionEntryBits p := by
      unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
      rw [Nat.ceilDiv_eq_add_pred_div]
      omega
    have : outputLimbs p gammaNumerator gammaDenominator = 2 := by
      unfold outputLimbs gammaNumerator gammaDenominator WORD_BITS OUTPUT_DIMENSION_BITS
        SIGN_BIT_COUNT
      rw [Nat.ceilDiv_eq_add_pred_div]
      have hlog : (34359738360 ⌈/⌉ 1 : Nat).log2 = 34 := by decide
      rw [hlog]
      have hbits : riscvDimensionEntryBits p ≤ 32 := by
        unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
        rw [Nat.ceilDiv_eq_add_pred_div]
        omega
      omega
    omega
  have hk8 : k ≤ 8 := by omega
  have iw : inputLimbs p = 1 := input_width (by omega) (by omega)
  have hsq : k * k ≤ 64 := Nat.mul_le_mul hk8 hk8
  unfold fixedSpaceBits spaceBound inputBytes outputBytes WORD_BITS
  rw [iw, one]
  have : Copy64.image.byteSize = 56 := by decide
  rw [this]
  omega

/-- Buffers, code and scratch stay inside the claimed space at every covered
layout, and the writable regions remain below the empty read-only data area. -/
private theorem layout {p k : Nat} (pos : 0 < k) (hk : k ≤ p) (hp : p ≤ 64) :
    DimensionLayoutValid p k Copy64.image spaceBound gammaNumerator gammaDenominator := by
  have iw : inputLimbs p = 1 := input_width (by omega) (by omega)
  have hk64 : k ≤ 64 := by omega
  have hsq : k * k ≤ 4096 := Nat.mul_le_mul hk64 hk64
  have bytes : Copy64.image.byteSize = 56 := by decide
  have hw := output_width (p := p) (by omega) hp
  have hprod : k * outputLimbs p gammaNumerator gammaDenominator ≤ 128 := by
    rcases hw with h | h <;> rw [h] <;> omega
  refine ⟨?_, ?_, ?_⟩
  · rw [bytes]; unfold Riscv.MAX_PROGRAM_BYTES; norm_num
  · unfold fixedSpaceBits spaceBound inputBytes outputBytes WORD_BITS
    rw [iw, bytes]
    rcases hw with h | h <;> rw [h] <;> omega
  · -- The writable regions end far below `2 ^ 64`, the base of the empty data area.
    have hdata : Riscv.dataBase Copy64.image = 2 ^ 64 := by
      unfold Riscv.dataBase Riscv.MEMORY_BYTES
      decide
    have hbound : (spaceBound - fixedSpaceBits p k Copy64.image gammaNumerator
        gammaDenominator) / 8 ≤ 34120 := by
      refine le_trans (Nat.div_le_div_right (Nat.sub_le _ _)) ?_
      unfold spaceBound; norm_num
    have hprod' : 8 * k * outputLimbs p gammaNumerator gammaDenominator ≤ 1024 := by
      rw [Nat.mul_assoc]; omega
    simp only [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, iw, hdata]
    unfold DIMENSION_INPUT_BASE
    omega

/-- One image and one budget cover every admitted dimension and encoding. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension n; decide, by rw [image_eq]; decide, by
    unfold cycleBound MAX_CYCLES; norm_num, by unfold gammaNumerator gammaDenominator; decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  rw [image_eq]
  refine ⟨layout hk hkp hpn, ?_⟩
  apply riscvDimensionSolvesWithin_of_deterministic
  intro basis input
  have fuel : 7 * k + 8 ≤ cycleBound := by unfold cycleBound; omega
  have hg : Copy64.gammaNum = gammaNumerator := rfl
  have hd : Copy64.gammaDen = gammaDenominator := rfl
  obtain ⟨halted, output, cycles⟩ := Copy64.run basis hk hkp hpn spaceBound
    (input_width (by omega) hpn) (output_width (by omega) hpn)
    (fun one => scratch_room hk hkp hpn one) fuel input
  rw [hg, hd] at output
  refine ⟨halted, ?_, cycles.le.trans fuel⟩
  rw [output]
  unfold gammaNumerator gammaDenominator
  exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
