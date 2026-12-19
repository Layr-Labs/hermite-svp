import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 768
def cycleBound : Nat := 10111
def spaceBound : Nat := 151352320
def gammaNumerator : Nat := 11400389989465851450335027100621048779511341057210682346409062895
def gammaDenominator : Nat := 1

private theorem layout_widths {p : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 768) :
    inputLimbs p ≤ 4 ∧
      inputLimbs p < outputLimbs p gammaNumerator gammaDenominator ∧
      outputLimbs p gammaNumerator gammaDenominator ≤ 7 := by
  have upper := firstColumn_entryBits_le hp
  have lower : 17 ≤ riscvDimensionEntryBits p := by
    change 17 ≤ (p ⌈/⌉ 4) + 16
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  have iw : inputLimbs p = (riscvDimensionEntryBits p + 1 + 64 - 1) / 64 := by
    change (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 = _
    rfl
  have hc : (gammaNumerator ⌈/⌉ gammaDenominator).log2 + 1 = 213 := by decide
  have ow : outputLimbs p gammaNumerator gammaDenominator =
      (riscvDimensionEntryBits p + 10 + 213 + 1 + 64 - 1) / 64 := by
    unfold outputLimbs
    dsimp only
    rw [hc]
    rfl
  rw [iw, ow]
  omega

private theorem layout_band {p k : Nat} (hp1 : 1 ≤ p) (hkp : k ≤ p) (hp : p ≤ 768) :
    FirstColumnCopy.Band k (inputLimbs p) (outputLimbs p gammaNumerator gammaDenominator) := by
  have bits : riscvDimensionEntryBits p = (p + 4 - 1) / 4 + 16 := by
    change (p ⌈/⌉ 4) + 16 = _
    rw [Nat.ceilDiv_eq_add_pred_div]
  have iw : inputLimbs p = (riscvDimensionEntryBits p + 1 + 64 - 1) / 64 := by
    change (riscvDimensionEntryBits p + 1) ⌈/⌉ 64 = _
    rfl
  have hc : (gammaNumerator ⌈/⌉ gammaDenominator).log2 + 1 = 213 := by decide
  have ow : outputLimbs p gammaNumerator gammaDenominator =
      (riscvDimensionEntryBits p + 10 + 213 + 1 + 64 - 1) / 64 := by
    unfold outputLimbs
    dsimp only
    rw [hc]
    rfl
  unfold FirstColumnCopy.Band
  rw [iw, ow, bits]
  by_cases h0 : p ≤ 64
  · exact Or.inl ⟨by omega, by omega, by omega⟩
  · apply Or.inr
    by_cases h1 : p ≤ 188
    · exact Or.inl ⟨by omega, by omega, by omega⟩
    · apply Or.inr
      by_cases h2 : p ≤ 320
      · exact Or.inl ⟨by omega, by omega, by omega⟩
      · apply Or.inr
        by_cases h3 : p ≤ 444
        · exact Or.inl ⟨by omega, by omega, by omega⟩
        · apply Or.inr
          by_cases h4 : p ≤ 576
          · exact Or.inl ⟨by omega, by omega, by omega⟩
          · apply Or.inr
            by_cases h5 : p ≤ 700
            · exact Or.inl ⟨by omega, by omega, by omega⟩
            · apply Or.inr
              exact ⟨by omega, by omega, by omega⟩

private theorem layout_valid {p k : Nat} (hp1 : 1 ≤ p) (hkp : k ≤ p) (hp : p ≤ 768) :
    DimensionLayoutValid p k image spaceBound gammaNumerator gammaDenominator := by
  obtain ⟨iw, _, ow⟩ := layout_widths hp1 hp
  have hk : k ≤ 768 := by omega
  have square : k * k ≤ 768 * 768 := Nat.mul_le_mul hk hk
  have inputSize : k * k * inputLimbs p ≤ 768 * 768 * 4 :=
    Nat.mul_le_mul square iw
  have outputSize : k * outputLimbs p gammaNumerator gammaDenominator ≤ 768 * 7 :=
    Nat.mul_le_mul hk ow
  have ib : inputBytes p k ≤ 18874376 := by unfold inputBytes; omega
  have ob : outputBytes p k gammaNumerator gammaDenominator ≤ 43008 := by
    unfold outputBytes
    rw [Nat.mul_assoc]
    omega
  have size : image.byteSize = 1392 := by rfl
  have dataEnd : Riscv.dataBase image = 2 ^ 64 := by rfl
  have fixed : fixedSpaceBits p k image gammaNumerator gammaDenominator =
      2112 + 8 * (1392 + inputBytes p k +
        outputBytes p k gammaNumerator gammaDenominator) := by
    simp only [fixedSpaceBits, size, WORD_BITS]
  unfold DimensionLayoutValid
  refine ⟨?_, ?_, ?_⟩
  · rw [size]; decide
  · rw [fixed]; unfold spaceBound; omega
  · simp only [dimensionRegions, riscvDimensionOutputBase, fixed, dataEnd,
      DIMENSION_INPUT_BASE, spaceBound]
    omega

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have hp1 : 1 ≤ p := by omega
  obtain ⟨iw, order, ow⟩ := layout_widths hp1 hpn
  constructor
  · exact layout_valid hp1 hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    obtain ⟨halted, output, cycles⟩ :=
      FirstColumnCopy.run (W := cycleBound) basis hk hkp (by omega) spaceBound gammaNumerator
        gammaDenominator (layout_band hp1 hkp hpn) (by unfold cycleBound; omega) input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.trans (by unfold cycleBound; omega)⟩
    rw [output, show gammaNumerator = 11400389989465851450335027100621048779511341057210682346409062895 by rfl, show gammaDenominator = 1 by rfl]
    exact firstColumn_short hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
