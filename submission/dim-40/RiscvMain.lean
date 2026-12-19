import DeterministicCertificate
import RiscvArtifact
import Submission.Unrolled40

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 40

def cycleBound : Nat := 204

def spaceBound : Nat := 119360

def gammaNumerator : Nat := 424433716370287

def gammaDenominator : Nat := 1000000

set_option maxRecDepth 4096 in
private theorem image_eq_unrolled : image = Unrolled40.image := rfl

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by rw [image_eq_unrolled]; exact Unrolled40.code_nonempty, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · rw [image_eq_unrolled]
    exact Unrolled40.layout_valid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [image_eq_unrolled]
    exact Unrolled40.run hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
