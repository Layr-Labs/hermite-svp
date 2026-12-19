import DeterministicCertificate
import RiscvArtifact
import Submission.RiscvLLLMain

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 12

def cycleBound : Nat := 75892000000000

def spaceBound : Nat := 439200

def gammaNumerator : Nat := 2213987

def gammaDenominator : Nat := 1000000

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, ?_, by decide, by decide, ?_⟩
  · change 0 < RiscvArtifact.image.code.length
    rw [LLL12.artifact_code_len]
    decide
  · intro p k hk hkp hpn
    exact ⟨LLL12.layout_valid hk hkp hpn, LLL12.lll_program_solves hk hkp hpn⟩

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
