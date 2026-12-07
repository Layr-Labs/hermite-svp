import Challenge
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def maxDimension : Nat := 2

def cycleBound : Nat := 7

def deltaNumerator : Nat := 4294967295

def deltaDenominator : Nat := 1

theorem certificate :
    RiscvPrefixCertificate maxDimension image cycleBound deltaNumerator deltaDenominator := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  intro n hn hmax
  change n ≤ 2 at hmax
  have dim : n = 2 := by omega
  subst n
  refine ⟨⟨by decide, by decide⟩, by decide, riscvDimensionBuffers_valid (by decide) (by decide),
    by decide, by decide, by decide, by decide, ?_⟩
  intro basis input
  obtain ⟨halted, cycles, output⟩ := FirstColumnCopy.run basis input
  refine ⟨halted, ?_, cycles.le⟩
  rw [show image = FirstColumnCopy.image from rfl, show cycleBound = 7 from rfl, output]
  exact firstColumn_short (by decide) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
