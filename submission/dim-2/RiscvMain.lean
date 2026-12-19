import DeterministicCertificate
import RiscvArtifact
import Submission.Machine

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 1098370726345310213

def spaceBound : Nat := 3424

def gammaNumerator : Nat := 87967528

def gammaDenominator : Nat := 81863009

/-- One 27-instruction modular-wrap exhaustive RV64IM SVP kernel covers every admitted dimension
and encoding on `dim-2` with `S = 3424`, `W = 1098370726345310213`, and `γ = 87967528 / 81863009`. -/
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
    rw [show image = Enum27.image by rfl]
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · obtain ⟨h1, h2, h3⟩ := Enum27.run_k1 hkp hpn basis input
      exact ⟨h1, h3, h2⟩
    · have hp2 : p = 2 := by omega
      subst hp2
      obtain ⟨h1, h2, h3⟩ := Enum27.run_k2 basis input
      exact ⟨h1, h3, h2⟩

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
