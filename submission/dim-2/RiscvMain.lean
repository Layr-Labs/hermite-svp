import DeterministicCertificate
import RiscvArtifact
import Submission.Gauss32Machine

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 496

def spaceBound : Nat := 3584

def gammaNumerator : Nat := 87967528

def gammaDenominator : Nat := 81863009

private theorem image_eq_gauss32 : image = Gauss32.image := by
  rfl

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  have himg : image = Gauss32.image := image_eq_gauss32
  refine ⟨by unfold SupportedDimension; decide,
    by rw [himg]; decide,
    by unfold cycleBound MAX_CYCLES; norm_num, by norm_num [gammaNumerator, gammaDenominator], ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · unfold DimensionLayoutValid dimensionRegions fixedSpaceBits Riscv.dataBase
    rw [himg]
    interval_cases p <;> interval_cases k <;> decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [himg]
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · exact Gauss32.run_k1 (by omega) basis input
    · have hp2 : p = 2 := by omega
      subst hp2
      exact Gauss32.run_k2 basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
