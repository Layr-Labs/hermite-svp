import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 16

def spaceBound : Nat := 2880

def gammaNumerator : Nat := 1048576

def gammaDenominator : Nat := 1

/-- The same image copies its input's first column at both starter dimensions.
No scratch memory or random draws are needed for either certificate. -/
private theorem copyCertificate (dimension : Nat) (dims : dimension = 2 ∨ dimension = 4) :
    RiscvDimensionCertificate dimension image (6 * dimension + 4)
      (fixedSpaceBits dimension image 1048576 1) 1048576 1 := by
  refine ⟨⟨by omega, by omega⟩, by decide, ?_, by omega, ?_, by decide, by decide, ?_⟩
  · unfold DimensionLayoutValid
    rcases dims with rfl | rfl <;> decide
  · rcases dims with rfl | rfl <;> decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis dims input
    rw [show image = FirstColumnCopy.image by rfl]
    refine ⟨halted, ?_, cycles.le⟩
    rw [output]
    exact firstColumn_short dims basis input (by omega)

/-- Choose the certificate corresponding to this submission's exact dimension. -/
theorem certificate : RiscvDimensionCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  exact copyCertificate n (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
