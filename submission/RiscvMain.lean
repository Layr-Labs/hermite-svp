import Challenge
import RiscvArtifact
import Submission.PlaneRun

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def maxDimension : Nat := 2

def cycleBound : Nat := 34

def deltaNumerator : Nat := 55112

def deltaDenominator : Nat := 1

theorem certificate :
    RiscvPrefixCertificate maxDimension image cycleBound deltaNumerator deltaDenominator := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  intro n hn hmax
  have : n = 2 := by change n ≤ 2 at hmax; omega
  subst n
  refine ⟨⟨by decide, by decide⟩, by decide, riscvDimensionBuffers_valid (by decide) (by decide),
    by decide, by decide, by decide, by decide, ?_⟩
  intro basis input
  obtain ⟨halted, out, cycles⟩ := Plane.run basis input
  refine ⟨halted, ?_, cycles⟩
  change ScaledShortVector 55112 1 basis (riscvOutputAt (riscvDimensionOutputBase 2)
    (Riscv.execute RiscvArtifact.image 34 (riscvDimensionInitial RiscvArtifact.image basis)).state)
  rw [out]; exact Plane.chosen_short basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
