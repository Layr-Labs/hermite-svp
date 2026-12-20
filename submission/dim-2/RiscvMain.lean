import DeterministicCertificate
import RiscvArtifact
import Submission.Compact44

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 369

def spaceBound : Nat := 3968

def gammaNumerator : Nat := 87967528

def gammaDenominator : Nat := 81863009

private theorem image_eq_compact44 : image = Compact44.image := by
  have hcode : RiscvArtifact.image.code = Compact44.image.code := by decide
  have hdata : RiscvArtifact.image.data = Compact44.image.data := rfl
  cases h1 : RiscvArtifact.image with
  | mk c1 d1 =>
    cases h2 : Compact44.image with
    | mk c2 d2 =>
      simp only [h1, h2] at hcode hdata
      simp only [image, h1, hcode, hdata]

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  have himg : image = Compact44.image := image_eq_compact44
  have himg_sz : image.byteSize = 176 := by rw [himg]; decide
  have himg_len : image.code.length = 44 := by rw [himg]; decide
  have himg_data : image.data.length = 0 := by rw [himg]; rfl
  refine ⟨by unfold SupportedDimension; decide,
    by rw [himg_len]; omega,
    by unfold cycleBound MAX_CYCLES; norm_num, by norm_num [gammaNumerator, gammaDenominator], ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · unfold DimensionLayoutValid dimensionRegions fixedSpaceBits Riscv.dataBase
    rw [himg_sz, himg_data]
    interval_cases p <;> interval_cases k <;> decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [himg]
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · exact Compact44.run_k1 (by omega) basis input
    · have hp2 : p = 2 := by omega
      subst hp2
      exact Compact44.run_k2 basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
