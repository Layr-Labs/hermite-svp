import DeterministicCertificate
import RiscvArtifact
import Submission.Mid2SMachine

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 230

def spaceBound : Nat := 10944

def gammaNumerator : Nat := 87967528

def gammaDenominator : Nat := 81863009

set_option maxRecDepth 2000 in
private theorem image_eq_mid2s : image = Mid2S.image := by
  have hcode : RiscvArtifact.image.code = Mid2S.image.code := by
    have h0 : RiscvArtifact.image.code.take 60 = Mid2S.code0 := by decide
    have h1 : (RiscvArtifact.image.code.drop 60).take 60 = Mid2S.code1 := by decide
    have h2 : (RiscvArtifact.image.code.drop 120).take 60 = Mid2S.code2 := by decide
    have h3 : (RiscvArtifact.image.code.drop 180).take 60 = Mid2S.code3 := by decide
    have h4 : RiscvArtifact.image.code.drop 240 = Mid2S.code4 := by decide
    have hsplit : ∀ (l : List (BitVec 32)),
        l = l.take 60 ++ (l.drop 60).take 60 ++ (l.drop 120).take 60 ++
          (l.drop 180).take 60 ++ l.drop 240 := fun l => by
      have step : ∀ (k : Nat), l.drop k = (l.drop k).take 60 ++ l.drop (k + 60) := fun k => by
        simp [Nat.add_comm]
      have s0 := (List.take_append_drop 60 l).symm
      rw [step 60, step 120, step 180] at s0
      simpa [List.append_assoc] using s0
    rw [hsplit RiscvArtifact.image.code, h0, h1, h2, h3, h4]
    simp only [Mid2S.image, List.append_assoc]
  have hdata : RiscvArtifact.image.data = Mid2S.image.data := rfl
  cases h1 : RiscvArtifact.image with
  | mk c1 d1 =>
    cases h2 : Mid2S.image with
    | mk c2 d2 =>
      simp only [h1, h2] at hcode hdata
      simp only [image, h1, hcode, hdata]

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  have himg : image = Mid2S.image := image_eq_mid2s
  have himg_sz : image.byteSize = 1048 := by rw [himg]; exact Mid2S.image_byteSize
  have himg_data : image.data.length = 0 := by rw [himg]; rfl
  refine ⟨by unfold SupportedDimension; decide,
    by rw [himg, Mid2S.image_code_length]; omega,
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
    · exact Mid2S.run_k1 (by omega) basis input
    · have hp2 : p = 2 := by omega
      subst hp2
      exact Mid2S.run_k2 basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
