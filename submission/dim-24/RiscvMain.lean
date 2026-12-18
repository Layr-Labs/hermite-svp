import DeterministicCertificate
import RiscvArtifact
import Submission.Unrolled24

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 24

def cycleBound : Nat := 75

def spaceBound : Nat := 42976

def gammaNumerator : Nat := 20547804149126

def gammaDenominator : Nat := 1000000

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · rw [show image = Unrolled24.image by rfl]
    exact Unrolled24.layout_valid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [show image = Unrolled24.image by rfl]
    exact Unrolled24.run hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
