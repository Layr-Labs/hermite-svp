import DeterministicCertificate
import RiscvArtifact
import Submission.Machine

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 54458247204134977541

def spaceBound : Nat := 3296

def gammaNumerator : Nat := 45301

def gammaDenominator : Nat := 250

/-- One 23-instruction `outputBase`-step bounded RV64IM SVP kernel covers every admitted dimension
and encoding on `dim-2` with `S = 3296`, `W = 54458247204134977541`, and `γ = 45301 / 250`. -/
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
    unfold cycleBound spaceBound gammaNumerator gammaDenominator
    rw [show image = Enum23.image by rfl]
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · exact Enum23.run_k1 hkp hpn basis input
    · have hp2 : p = 2 := by omega
      subst hp2
      exact Enum23.run_k2 basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
