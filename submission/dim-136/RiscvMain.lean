import DeterministicCertificate
import RiscvArtifact
import Submission.Unrolled136

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 136

def cycleBound : Nat := 684

def spaceBound : Nat := 1225216

def gammaNumerator : Nat := 13130136390420279726379

def gammaDenominator : Nat := 1000000

set_option maxRecDepth 16384 in
private theorem image_eq_unrolled : image = Unrolled136.image := rfl

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by rw [image_eq_unrolled]; exact Unrolled136.code_nonempty, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · rw [image_eq_unrolled]
    exact Unrolled136.layout_valid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [image_eq_unrolled]
    exact Unrolled136.run hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
