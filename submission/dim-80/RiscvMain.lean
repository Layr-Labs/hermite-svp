import DeterministicCertificate
import RiscvArtifact
import Submission.Unrolled80

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 80

def cycleBound : Nat := 403

def spaceBound : Nat := 434912

def gammaNumerator : Nat := 614645685430701207

def gammaDenominator : Nat := 1000000

set_option maxRecDepth 8192 in
private theorem image_eq_unrolled : image = Unrolled80.image := rfl

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by rw [image_eq_unrolled]; exact Unrolled80.code_nonempty, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · rw [image_eq_unrolled]
    exact Unrolled80.layout_valid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [image_eq_unrolled]
    exact Unrolled80.run hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
