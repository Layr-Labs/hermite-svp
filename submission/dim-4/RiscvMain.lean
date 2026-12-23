import DeterministicCertificate
import RiscvArtifact
import Submission.ProofK123
import Submission.ProofK4

namespace HermiteSVP.RiscvChallenge

open HermiteSVP.Dim4

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 4

def cycleBound : Nat := 122

def spaceBound : Nat := 7968

def gammaNumerator : Nat := 115853

def gammaDenominator : Nat := 10

set_option maxRecDepth 8192 in
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · unfold DimensionLayoutValid
    interval_cases p <;> interval_cases k <;> decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [show image = Dim4.image by rfl,
        show cycleBound = W_CLAIM by rfl,
        show spaceBound = S_CLAIM by rfl,
        show gammaNumerator = GAMMA_NUM by rfl,
        show gammaDenominator = GAMMA_DEN by rfl]
    have hp0 : 0 < p := by omega
    have hk4 : k ≤ 4 := by omega
    interval_cases k
    · exact run_k1 hp0 hkp hpn basis input
    · exact run_k2 hp0 hkp hpn basis input
    · exact run_k3 hp0 hkp hpn basis input
    · exact run_k4 hp0 hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
