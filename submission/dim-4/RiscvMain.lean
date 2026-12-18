import DeterministicCertificate
import Submission.Four
import Submission.Short

namespace HermiteSVP.RiscvChallenge

open Cramer

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 4
def cycleBound : Nat := 125
def spaceBound : Nat := 7424
def gammaNumerator : Nat := 11586
def gammaDenominator : Nat := 1

/-- The 124 words of code, 33 architectural words, 17 input words and
four output words exhaust the space budget at the full dimension. -/
theorem fullSpace : fixedSpaceBits n n image gammaNumerator gammaDenominator = spaceBound ∧
    (dimensionRegions n n image spaceBound gammaNumerator gammaDenominator).scratch.2 = 0 := by
  decide +kernel

private theorem solves (k : Nat) (hk : 0 < k) (bound : k ≤ 4) :
    RiscvDimensionSolvesWithin k k image cycleBound spaceBound gammaNumerator gammaDenominator := by
  apply riscvDimensionSolvesWithin_of_deterministic
  intro B input
  have bits : riscvDimensionEntryBits k = 17 := by interval_cases k <;> rfl
  obtain ⟨nz, fit⟩ := input
  rw [bits] at fit
  suffices ∃ v, Solved B v ∧ HermiteShortVector 11586 1 B v by
    obtain ⟨v, ⟨ok, out, cycles⟩, short⟩ := this
    exact ⟨ok, out.symm ▸ short, cycles⟩
  interval_cases k
  · exact ⟨_, run1 B fit, short1 B nz⟩
  · by_cases small : Small B.det 131072
    · exact ⟨_, (run2 B fit).1 small, small2 B nz small⟩
    · exact ⟨_, (run2 B fit).2 small, large2 B nz fit small⟩
  · by_cases small : Small B.det 262144
    · exact ⟨_, (run3 B fit).1 small, small3 B nz small⟩
    · exact ⟨_, (run3 B fit).2 small, large3 B nz fit small⟩
  · by_cases small : Small B.det 262144
    · exact ⟨_, (run4 B fit).1 small, small4 B nz small⟩
    · exact ⟨_, (run4 B fit).2 small, large4 B nz fit small⟩

private theorem samePrecision {p k : Nat} (width : riscvDimensionEntryBits p =
    riscvDimensionEntryBits k) :
    RiscvDimensionSolvesWithin p k image cycleBound spaceBound gammaNumerator gammaDenominator =
    RiscvDimensionSolvesWithin k k image cycleBound spaceBound gammaNumerator gammaDenominator := by
  have iw : inputLimbs p = inputLimbs k := by unfold inputLimbs; rw [width]
  have ow : outputLimbs p gammaNumerator gammaDenominator =
      outputLimbs k gammaNumerator gammaDenominator := by unfold outputLimbs; rw [width]
  have words (B : Basis k) : dimensionInputWord p B = dimensionInputWord k B := by
    funext i
    cases i <;> simp only [dimensionInputWord, iw]
  have out : riscvDimensionOutput p k gammaNumerator gammaDenominator =
      riscvDimensionOutput k k gammaNumerator gammaDenominator := by
    funext s i
    simp only [riscvDimensionOutput, riscvDimensionOutputBase, inputBytes, iw, ow]
  simp only [RiscvDimensionSolvesWithin, RiscvDimensionInput, riscvDimensionInitial,
    out, dimensionRegions, fixedSpaceBits, riscvDimensionOutputBase,
    inputBytes, outputBytes, width, words, iw, ow]
  rfl

/-- All ten precision/dimension pairs use 17 magnitude bits and one limb
per coordinate, so the run at precision k applies unchanged. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · unfold DimensionLayoutValid
    interval_cases p <;> interval_cases k <;> decide
  · have width : riscvDimensionEntryBits p = riscvDimensionEntryBits k := by
      interval_cases p <;> interval_cases k <;> rfl
    rw [samePrecision width]
    exact solves k hk (by omega)

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
