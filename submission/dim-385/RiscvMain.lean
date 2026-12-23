import DeterministicCertificate
import RiscvArtifact
import Submission.Proof

namespace HermiteSVP.RiscvChallenge

open HermiteSVP.Dim385

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 385

def cycleBound : Nat := 3193

def spaceBound : Nat := 19078848

def gammaNumerator : Nat := 20376044235182643832311023483862714906

def gammaDenominator : Nat := 100

set_option maxRecDepth 8192 in
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · rw [show image = Dim385.image by rfl,
        show spaceBound = S_CLAIM by rfl,
        show gammaNumerator = GAMMA_NUM by rfl,
        show gammaDenominator = GAMMA_DEN by rfl]
    exact layout_valid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [show image = Dim385.image by rfl,
        show cycleBound = W_CLAIM by rfl,
        show spaceBound = S_CLAIM by rfl,
        show gammaNumerator = GAMMA_NUM by rfl,
        show gammaDenominator = GAMMA_DEN by rfl]
    exact run_all (by omega) hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
