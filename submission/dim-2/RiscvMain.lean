import DeterministicCertificate
import RiscvArtifact
import Submission.Reduce

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 907

def spaceBound : Nat := 4320

def gammaNumerator : Nat := 8527672

def gammaDenominator : Nat := 7935893

/-- One image and one budget cover every admitted dimension and encoding.
At `k = 1` the single basis entry is returned; at `k = 2` Lagrange-Gauss
reduction returns a vector within `8527672/7935893` of Hermite's bound. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have himg : image = GaussReduce.image := by rfl
  constructor
  · unfold DimensionLayoutValid
    rw [himg]
    interval_cases p <;> interval_cases k <;> decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [himg]
    interval_cases p <;> interval_cases k
    · exact GaussReduce.run_one (by omega) (by omega) basis spaceBound cycleBound
        (by unfold cycleBound; omega) input
    · exact GaussReduce.run_one (by omega) (by omega) basis spaceBound cycleBound
        (by unfold cycleBound; omega) input
    · exact GaussReduce.run_two basis spaceBound cycleBound
        (by unfold cycleBound; omega) input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
