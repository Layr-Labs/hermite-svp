import DeterministicCertificate
import RiscvArtifact
import Submission.Dim2

namespace HermiteSVP.RiscvChallenge

open HermiteSVP.Dim2Mod

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 39

def spaceBound : Nat := 3712

def gammaNumerator : Nat := 362039

def gammaDenominator : Nat := 1000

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
    rw [show image = Dim2Mod.image by rfl,
        show cycleBound = W_CLAIM by rfl,
        show spaceBound = S_CLAIM by rfl,
        show gammaNumerator = GAMMA_NUM by rfl,
        show gammaDenominator = GAMMA_DEN by rfl]
    have hp0 : 0 < p := by omega
    have hk2 : k ≤ 2 := by omega
    interval_cases k
    · exact run_k1 hp0 hkp hpn basis input
    · exact run_k2 hp0 hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
