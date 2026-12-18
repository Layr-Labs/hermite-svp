import DeterministicCertificate
import Submission.Four
import Submission.Five
import Submission.Short

namespace HermiteSVP.RiscvChallenge

open Cramer

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 5
def cycleBound : Nat := 363
def spaceBound : Nat := 16224
def gammaNumerator : Nat := 42084
def gammaDenominator : Nat := 1

private theorem solveBasis {k : Nat} (hk : 0 < k) (bound : k ≤ 5)
    (B : Basis k) (nz : B.det ≠ 0) (fit : EntriesFit 18 B) :
    ∃ v, Solved B v ∧ HermiteShortVector 42084 1 B v := by
  interval_cases k
  · exact ⟨_, run1 B fit, short1 B nz⟩
  · by_cases small : Small B.det 262144
    · exact ⟨_, (run2 B fit).1 small, small2 B nz small⟩
    · exact ⟨_, (run2 B fit).2 small, large2 B nz fit small⟩
  · by_cases small : Small B.det 524288
    · exact ⟨_, (run3 B fit).1 small, small3 B nz small⟩
    · exact ⟨_, (run3 B fit).2 small, large3 B nz fit small⟩
  · by_cases small : Small B.det 524288
    · exact ⟨_, (run4 B fit).1 small, small4 B nz small⟩
    · exact ⟨_, (run4 B fit).2 small, large4 B nz fit small⟩
  · by_cases small : Small B.det 524288
    · exact ⟨_, (run5 B fit).1 small, small5 B nz small⟩
    · exact ⟨_, (run5 B fit).2 small, large5 B nz fit small⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · unfold DimensionLayoutValid
    interval_cases p <;> interval_cases k <;> decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro B input
    obtain ⟨nz, entries⟩ := input
    have fit : EntriesFit 18 B := by
      intro i j
      apply lt_of_lt_of_le (entries i j)
      interval_cases p <;> decide
    obtain ⟨v, solved, short⟩ := solveBasis hk (by omega) B nz fit
    -- Both layouts use one limb per coordinate throughout this prefix.
    let result := Riscv.execute image cycleBound (riscvDimensionInitial p image B
      spaceBound gammaNumerator gammaDenominator)
      (some (dimensionRegions p k image spaceBound gammaNumerator gammaDenominator))
    have same : result.exit = .success ∧
        riscvDimensionOutput p k gammaNumerator gammaDenominator result.state = v ∧
        result.cycles ≤ cycleBound := by
      have iw : inputLimbs p = inputLimbs k := by
        interval_cases p <;> interval_cases k <;> rfl
      have ow : outputLimbs p gammaNumerator gammaDenominator =
          outputLimbs k gammaNumerator gammaDenominator := by
        interval_cases p <;> interval_cases k <;> rfl
      have words (B : Basis k) : dimensionInputWord p B = dimensionInputWord k B := by
        funext i
        cases i <;> simp only [dimensionInputWord, iw]
      have out : riscvDimensionOutput p k gammaNumerator gammaDenominator =
          riscvDimensionOutput k k gammaNumerator gammaDenominator := by
        funext s i
        simp only [riscvDimensionOutput, riscvDimensionOutputBase, inputBytes, iw, ow]
      simp only [result, riscvDimensionInitial, out, dimensionRegions, fixedSpaceBits,
        riscvDimensionOutputBase, inputBytes, outputBytes, words, iw, ow]
      exact solved
    obtain ⟨ok, out, cycles⟩ := same
    exact ⟨ok, out.symm ▸ short, cycles⟩

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
