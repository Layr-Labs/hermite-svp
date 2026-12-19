import DeterministicCertificate
import RiscvArtifact
import Submission.Unrolled51

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 51

def cycleBound : Nat := 259

def spaceBound : Nat := 185440

def gammaNumerator : Nat := 3834025186133071

def gammaDenominator : Nat := 1000000

set_option maxRecDepth 4096 in
private theorem image_eq_unrolled : image = Unrolled51.image := rfl

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by rw [image_eq_unrolled]; exact Unrolled51.code_nonempty, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · rw [image_eq_unrolled]
    exact Unrolled51.layout_valid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [image_eq_unrolled]
    exact Unrolled51.run hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
