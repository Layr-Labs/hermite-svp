import DeterministicCertificate
import RiscvArtifact
import Submission.Machine

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 474

def spaceBound : Nat := 3680

def gammaNumerator : Nat := 87967528

def gammaDenominator : Nat := 81863009

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide,
    by unfold cycleBound MAX_CYCLES; norm_num, by norm_num [gammaNumerator, gammaDenominator], ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have himg : image = Gauss35.image := rfl
  constructor
  · unfold DimensionLayoutValid
    interval_cases p <;> interval_cases k <;> decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [himg]
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · exact Gauss35.run_k1 (by omega) basis input
    · have hp2 : p = 2 := by omega
      subst hp2
      exact Gauss35.run_k2 basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
