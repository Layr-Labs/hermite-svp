import DeterministicCertificate
import RiscvArtifact
import Submission.Dim3

namespace HermiteSVP.RiscvChallenge

open HermiteSVP.Dim3Mod

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 3

def cycleBound : Nat := 74

def spaceBound : Nat := 5568

def gammaNumerator : Nat := 3548

def gammaDenominator : Nat := 1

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
    rw [show image = Dim3Mod.image by rfl,
        show cycleBound = W_CLAIM by rfl,
        show spaceBound = S_CLAIM by rfl,
        show gammaNumerator = GAMMA_NUM by rfl,
        show gammaDenominator = GAMMA_DEN by rfl]
    have hp0 : 0 < p := by omega
    have hk3 : k ≤ 3 := by omega
    interval_cases k
    · exact run_k1 hp0 hkp hpn basis input
    · exact run_k2 hp0 hkp hpn basis input
    · exact run_k3 hp0 hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
