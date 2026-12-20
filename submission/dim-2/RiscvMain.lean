import DeterministicCertificate
import RiscvArtifact
import Submission.FastMachine

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 244

def spaceBound : Nat := 13760

def gammaNumerator : Nat := 87967528

def gammaDenominator : Nat := 81863009

private theorem image_eq_fast244 : image = Fast244.image := by
  have hcode : RiscvArtifact.image.code = Fast244.image.code := by
    have h0 : RiscvArtifact.image.code.take 68 = Fast244.code0 := by decide
    have h1 : (RiscvArtifact.image.code.drop 68).take 66 = Fast244.code1 := by decide
    have h2 : (RiscvArtifact.image.code.drop 134).take 54 = Fast244.code2 := by decide
    have h3 : (RiscvArtifact.image.code.drop 188).take 54 = Fast244.code3 := by decide
    have h4 : (RiscvArtifact.image.code.drop 242).take 54 = Fast244.code4 := by decide
    have h5 : RiscvArtifact.image.code.drop 296 = Fast244.code5 := by decide
    have hsplit : ∀ (l : List (BitVec 32)),
        l = l.take 68 ++ (l.drop 68).take 66 ++ (l.drop 134).take 54 ++
          (l.drop 188).take 54 ++ (l.drop 242).take 54 ++ l.drop 296 := fun l => by
      have s1 := (List.take_append_drop 68 l).symm
      have s2 : l.drop 68 = (l.drop 68).take 66 ++ l.drop 134 := by
        simpa [List.drop_drop] using (List.take_append_drop 66 (l.drop 68)).symm
      have s3 : l.drop 134 = (l.drop 134).take 54 ++ l.drop 188 := by
        simpa [List.drop_drop] using (List.take_append_drop 54 (l.drop 134)).symm
      have s4 : l.drop 188 = (l.drop 188).take 54 ++ l.drop 242 := by
        simpa [List.drop_drop] using (List.take_append_drop 54 (l.drop 188)).symm
      have s5 : l.drop 242 = (l.drop 242).take 54 ++ l.drop 296 := by
        simpa [List.drop_drop] using (List.take_append_drop 54 (l.drop 242)).symm
      calc l = l.take 68 ++ l.drop 68 := s1
        _ = l.take 68 ++ ((l.drop 68).take 66 ++ l.drop 134) := congrArg (l.take 68 ++ ·) s2
        _ = l.take 68 ++ ((l.drop 68).take 66 ++ ((l.drop 134).take 54 ++ l.drop 188)) :=
            congrArg (fun x => l.take 68 ++ ((l.drop 68).take 66 ++ x)) s3
        _ = l.take 68 ++ ((l.drop 68).take 66 ++ ((l.drop 134).take 54 ++ ((l.drop 188).take 54 ++ l.drop 242))) :=
            congrArg (fun x => l.take 68 ++ ((l.drop 68).take 66 ++ ((l.drop 134).take 54 ++ x))) s4
        _ = l.take 68 ++ ((l.drop 68).take 66 ++ ((l.drop 134).take 54 ++ ((l.drop 188).take 54 ++ ((l.drop 242).take 54 ++ l.drop 296)))) :=
            congrArg (fun x => l.take 68 ++ ((l.drop 68).take 66 ++ ((l.drop 134).take 54 ++ ((l.drop 188).take 54 ++ x)))) s5
        _ = _ := by simp only [List.append_assoc]
    rw [hsplit RiscvArtifact.image.code, h0, h1, h2, h3, h4, h5]
    simp only [Fast244.image, List.append_assoc]
  have hdata : RiscvArtifact.image.data = Fast244.image.data := rfl
  cases h1 : RiscvArtifact.image with
  | mk c1 d1 =>
    cases h2 : Fast244.image with
    | mk c2 d2 =>
      simp only [h1, h2] at hcode hdata
      simp only [image, h1, hcode, hdata]

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  have himg : image = Fast244.image := image_eq_fast244
  have himg_sz : image.byteSize = 1400 := by
    rw [himg]; unfold Riscv.Image.byteSize; rw [Fast244.image_code_length]; rfl
  have himg_data : image.data.length = 0 := by rw [himg]; rfl
  refine ⟨by unfold SupportedDimension; decide,
    by rw [himg, Fast244.image_code_length]; omega,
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
    · exact Fast244.run_k1 (by omega) basis input
    · have hp2 : p = 2 := by omega
      subst hp2
      exact Fast244.run_k2 basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
