import DeterministicCertificate
import RiscvArtifact
import Submission.Fast219Machine

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 219

def spaceBound : Nat := 23392

def gammaNumerator : Nat := 87967528

def gammaDenominator : Nat := 81863009

set_option maxRecDepth 2000 in
private theorem image_eq_fast219 : image = Fast219.image := by
  have hcode : RiscvArtifact.image.code = Fast219.image.code := by
    have h0  : RiscvArtifact.image.code.take 60 = Fast219.code0 := by decide
    have h1  : (RiscvArtifact.image.code.drop 60).take 60 = Fast219.code1 := by decide
    have h2  : (RiscvArtifact.image.code.drop 120).take 60 = Fast219.code2 := by decide
    have h3  : (RiscvArtifact.image.code.drop 180).take 60 = Fast219.code3 := by decide
    have h4  : (RiscvArtifact.image.code.drop 240).take 60 = Fast219.code4 := by decide
    have h5  : (RiscvArtifact.image.code.drop 300).take 60 = Fast219.code5 := by decide
    have h6  : (RiscvArtifact.image.code.drop 360).take 60 = Fast219.code6 := by decide
    have h7  : (RiscvArtifact.image.code.drop 420).take 60 = Fast219.code7 := by decide
    have h8  : (RiscvArtifact.image.code.drop 480).take 60 = Fast219.code8 := by decide
    have h9  : (RiscvArtifact.image.code.drop 540).take 60 = Fast219.code9 := by decide
    have h10 : RiscvArtifact.image.code.drop 600 = Fast219.code10 := by decide
    have hsplit : ∀ (l : List (BitVec 32)),
        l = l.take 60 ++ (l.drop 60).take 60 ++ (l.drop 120).take 60 ++
          (l.drop 180).take 60 ++ (l.drop 240).take 60 ++ (l.drop 300).take 60 ++
          (l.drop 360).take 60 ++ (l.drop 420).take 60 ++ (l.drop 480).take 60 ++
          (l.drop 540).take 60 ++ l.drop 600 := fun l => by
      have step : ∀ (k : Nat), l.drop k = (l.drop k).take 60 ++ l.drop (k + 60) := fun k => by
        simp [List.drop_drop, Nat.add_comm]
      have s0 := (List.take_append_drop 60 l).symm
      rw [step 60, step 120, step 180, step 240, step 300, step 360, step 420, step 480, step 540] at s0
      simpa [List.append_assoc] using s0
    rw [hsplit RiscvArtifact.image.code, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    simp only [Fast219.image, List.append_assoc]
  have hdata : RiscvArtifact.image.data = Fast219.image.data := rfl
  cases h1 : RiscvArtifact.image with
  | mk c1 d1 =>
    cases h2 : Fast219.image with
    | mk c2 d2 =>
      simp only [h1, h2] at hcode hdata
      simp only [image, h1, hcode, hdata]

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  have himg : image = Fast219.image := image_eq_fast219
  have himg_sz : image.byteSize = 2604 := by
    rw [himg]; unfold Riscv.Image.byteSize; rw [Fast219.image_code_length]; rfl
  have himg_data : image.data.length = 0 := by rw [himg]; rfl
  refine ⟨by unfold SupportedDimension; decide,
    by rw [himg, Fast219.image_code_length]; omega,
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
    · exact Fast219.run_k1 (by omega) basis input
    · have hp2 : p = 2 := by omega
      subst hp2
      exact Fast219.run_k2 basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
