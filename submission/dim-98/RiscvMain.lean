import DeterministicCertificate
import RiscvArtifact
import Submission.Unrolled98

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 98

def cycleBound : Nat := 493

def spaceBound : Nat := 645152

def gammaNumerator : Nat := 21769219583818424701

def gammaDenominator : Nat := 1000000

set_option maxRecDepth 8192 in
private theorem image_eq_unrolled : image = Unrolled98.image := rfl

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by rw [image_eq_unrolled]; exact Unrolled98.code_nonempty, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · rw [image_eq_unrolled]
    exact Unrolled98.layout_valid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [image_eq_unrolled]
    exact Unrolled98.run hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
