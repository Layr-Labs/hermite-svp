import Challenge
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def maxDimension : Nat := 1024

def cycleBound : Nat := 4103

def deltaNumerator : Nat := 70373039128559

def deltaDenominator : Nat := 16385

theorem certificate :
    RiscvPrefixCertificate maxDimension image cycleBound deltaNumerator deltaDenominator := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  intro n hn hmax
  have supported : SupportedDimension n := ⟨hn, hmax⟩
  refine ⟨supported, by decide, riscvDimensionBuffers_valid hmax (by decide),
    by decide, by decide, by decide, by decide, ?_⟩
  intro basis input
  have enough : 4 * n + 7 ≤ cycleBound := by
    change n ≤ 1024 at hmax
    change 4 * n + 7 ≤ 4103
    omega
  obtain ⟨halted, output, cycles⟩ := FirstColumnCopy.run basis supported input enough
  refine ⟨halted, ?_, cycles.le.trans enough⟩
  rw [show image = FirstColumnCopy.image from rfl, output]
  exact firstColumn_short (by omega) hmax basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
