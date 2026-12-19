import DeterministicCertificate
import RiscvArtifact
import Submission.Machine

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 290

def spaceBound : Nat := 4288

def gammaNumerator : Nat := 87967528

def gammaDenominator : Nat := 81863009

/-- One 54-instruction SWAR Ping-Pong RV64IM Gauss kernel covers every admitted dimension
and encoding on `dim-2` with sharp `W = 290`, `S = 4288`, and `γ = 87967528 / 81863009`. -/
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
    rw [show image = Gauss37.image by rfl]
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · exact Gauss37.run_k1 hkp hpn basis input
    · have hp2 : p = 2 := by omega
      subst hp2
      exact Gauss37.run_k2 basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
