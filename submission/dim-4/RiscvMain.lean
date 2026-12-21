import DeterministicCertificate
import RiscvArtifact
import Submission.SVPProof

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 4

def cycleBound : Nat := 1202135

def spaceBound : Nat := 32544

def gammaNumerator : Nat := 429525935

def gammaDenominator : Nat := 361186819

private theorem image_eq_prog : RiscvArtifact.image = HermiteSVP.Dim4.Prog.image := by
  have h0 : RiscvArtifact.code_join_0_0.map (BitVec.ofNat 32) = HermiteSVP.Dim4.Prog.chunk_0 := rfl
  have h1 : RiscvArtifact.code_join_0_1.map (BitVec.ofNat 32) = HermiteSVP.Dim4.Prog.chunk_1 := rfl
  have h2 : RiscvArtifact.code_join_0_2.map (BitVec.ofNat 32) = HermiteSVP.Dim4.Prog.chunk_2 := rfl
  have h3 : RiscvArtifact.code_join_0_3.map (BitVec.ofNat 32) = HermiteSVP.Dim4.Prog.chunk_3 := rfl
  have h4 : RiscvArtifact.code_join_0_4.map (BitVec.ofNat 32) = HermiteSVP.Dim4.Prog.chunk_4 := rfl
  have h5 : RiscvArtifact.code_join_0_5.map (BitVec.ofNat 32) = HermiteSVP.Dim4.Prog.chunk_5 := rfl
  have h6 : RiscvArtifact.code_join_0_6.map (BitVec.ofNat 32) = HermiteSVP.Dim4.Prog.chunk_6 := rfl
  have h7 : RiscvArtifact.code_join_0_7.map (BitVec.ofNat 32) = HermiteSVP.Dim4.Prog.chunk_7 := rfl
  have h8 : RiscvArtifact.code_join_0_8.map (BitVec.ofNat 32) = HermiteSVP.Dim4.Prog.chunk_8 := rfl
  have h9 : RiscvArtifact.code_join_0_9.map (BitVec.ofNat 32) = HermiteSVP.Dim4.Prog.chunk_9 := rfl
  have h10 : RiscvArtifact.code_join_0_10.map (BitVec.ofNat 32) = HermiteSVP.Dim4.Prog.chunk_10 := rfl
  have h11 : RiscvArtifact.code_join_0_11.map (BitVec.ofNat 32) = HermiteSVP.Dim4.Prog.chunk_11 := rfl
  have h12 : RiscvArtifact.code_24.map (BitVec.ofNat 32) = HermiteSVP.Dim4.Prog.chunk_12 := rfl
  have hc : RiscvArtifact.image.code = HermiteSVP.Dim4.Prog.image.code := by
    simp only [RiscvArtifact.image, HermiteSVP.Dim4.Prog.image, HermiteSVP.Dim4.Prog.code,
      RiscvArtifact.code_join_4_0, RiscvArtifact.code_join_3_1, RiscvArtifact.code_join_3_0, RiscvArtifact.code_join_2_2, RiscvArtifact.code_join_2_1, RiscvArtifact.code_join_2_0, RiscvArtifact.code_join_1_5, RiscvArtifact.code_join_1_4, RiscvArtifact.code_join_1_3, RiscvArtifact.code_join_1_2, RiscvArtifact.code_join_1_1, RiscvArtifact.code_join_1_0,
      HermiteSVP.Dim4.Prog.tail_0, HermiteSVP.Dim4.Prog.tail_1, HermiteSVP.Dim4.Prog.tail_2, HermiteSVP.Dim4.Prog.tail_3, HermiteSVP.Dim4.Prog.tail_4, HermiteSVP.Dim4.Prog.tail_5, HermiteSVP.Dim4.Prog.tail_6, HermiteSVP.Dim4.Prog.tail_7, HermiteSVP.Dim4.Prog.tail_8, HermiteSVP.Dim4.Prog.tail_9, HermiteSVP.Dim4.Prog.tail_10, HermiteSVP.Dim4.Prog.tail_11, HermiteSVP.Dim4.Prog.tail_12,
      List.map_append, List.append_assoc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  have hd : RiscvArtifact.image.data = HermiteSVP.Dim4.Prog.image.data := rfl
  cases hA : RiscvArtifact.image; cases hP : HermiteSVP.Dim4.Prog.image
  rw [hA, hP] at hc hd; simp at hc hd; exact congrArg₂ Riscv.Image.mk hc hd

/-- One 781-instruction RV64IM image (v3 hyper-fast prefix Bareiss-LLL δ=1/2 + register-resident exact 4D SVP) and one uniform budget `(W = 1202135, S = 32544, γ = 429525935 / 361186819)` cover
every admitted dimension and precision encoding through cutoff 4. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide,
    by rw [show image = HermiteSVP.Dim4.Prog.image from image_eq_prog,
           HermiteSVP.Dim4.Prog.image_code_length]; decide,
    by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · rw [show image = HermiteSVP.Dim4.Prog.image from image_eq_prog]
    unfold DimensionLayoutValid dimensionRegions fixedSpaceBits
    have hbyte : HermiteSVP.Dim4.Prog.image.byteSize = 3124 := by
      rw [HermiteSVP.Dim4.Prog.image_byteSize]; rfl
    have hdb : Riscv.dataBase HermiteSVP.Dim4.Prog.image = Riscv.MEMORY_BYTES := by decide
    rw [hbyte, hdb]
    interval_cases p <;> interval_cases k <;> decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [show image = HermiteSVP.Dim4.Prog.image from image_eq_prog,
        show cycleBound = HermiteSVP.Dim4.CYCLE_BOUND from rfl,
        show spaceBound = HermiteSVP.Dim4.SPACE_BOUND from rfl,
        show gammaNumerator = HermiteSVP.Dim4.OUT_GAMMA_NUM from rfl,
        show gammaDenominator = HermiteSVP.Dim4.OUT_GAMMA_DEN from rfl]
    exact HermiteSVP.Dim4.run_exact_4d basis hk hkp (by omega) input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
