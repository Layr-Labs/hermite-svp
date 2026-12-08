import Challenge
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def maxDimension : Nat := 16

def cycleBound : Nat := 37

def deltaNumerator : Nat := 9007199252512769

def deltaDenominator : Nat := 2097152

set_option maxRecDepth 8000 in
theorem certificate :
    RiscvPrefixCertificate maxDimension image cycleBound deltaNumerator deltaDenominator := by
  refine ⟨⟨by decide,by decide⟩,?_⟩
  intro n hn hmax
  have bound : maxDimension ≤ 1024 := by decide
  have supported : SupportedDimension n := ⟨hn,hmax.trans bound⟩
  refine ⟨supported,by decide,riscvDimensionBuffers_valid supported.2 (by decide),
    by decide,by decide,by decide,by decide,?_⟩
  intro basis input
  have enough : 2*FirstColumnCopy.limit+5 ≤ cycleBound := by decide
  obtain ⟨halted,output,cycles⟩ := FirstColumnCopy.run basis hn hmax input enough
  refine ⟨halted, ?_, cycles.le.trans enough⟩
  rw [show image = FirstColumnCopy.image from rfl, output]
  exact firstColumn_short (by omega) hmax basis input

theorem image_matches_artifact : image = RiscvArtifact.image := rfl

end HermiteSVP.RiscvChallenge
