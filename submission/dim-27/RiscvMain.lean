import DeterministicCertificate
import RiscvArtifact
import Submission.Unrolled27

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 27

def cycleBound : Nat := 84

def spaceBound : Nat := 53248

def gammaNumerator : Nat := 43588480393734

def gammaDenominator : Nat := 1000000

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · rw [show image = Unrolled27.image by rfl]
    exact Unrolled27.layout_valid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [show image = Unrolled27.image by rfl]
    exact Unrolled27.run hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
