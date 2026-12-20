import DeterministicCertificate
import RiscvArtifact
import Submission.Machine

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 9520425758210654213

def spaceBound : Nat := 3296

def gammaNumerator : Nat := 9057

def gammaDenominator : Nat := 100

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide,
    by unfold cycleBound MAX_CYCLES; norm_num, by norm_num [gammaNumerator, gammaDenominator], ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have himg : image = Enum23.image := rfl
  constructor
  · unfold DimensionLayoutValid
    interval_cases p <;> interval_cases k <;> decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [himg]
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · exact Enum23.run_k1 (by omega) basis input
    · have hp2 : p = 2 := by omega
      subst hp2
      exact Enum23.run_k2 basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
