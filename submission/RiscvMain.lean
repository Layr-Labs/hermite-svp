import Challenge
import RiscvArtifact
import Submission.ReduceRun

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def maxDimension : Nat := 2

def cycleBound : Nat := 18557

def deltaNumerator : Nat := 5

def deltaDenominator : Nat := 6

theorem certificate :
    RiscvPrefixCertificate maxDimension image cycleBound deltaNumerator deltaDenominator := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  intro n hn hmax
  have : n = 2 := by change n ≤ 2 at hmax; omega
  subst n
  refine ⟨⟨by decide, by decide⟩, by decide, riscvDimensionBuffers_valid (by decide) (by decide),
    by decide, by decide, by decide, by decide, ?_⟩
  intro basis input
  exact PlanarReduction.run basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
