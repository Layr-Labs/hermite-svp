import DeterministicCertificate
import RiscvArtifact
import Submission.Proof

namespace HermiteSVP.RiscvChallenge

open HermiteSVP.Dim990

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 990

def cycleBound : Nat := 17223

def spaceBound : Nat := 314218176

def gammaNumerator : Nat := 93268813624477440496926829137426424542749521869361717414694731855308280551703389815

def gammaDenominator : Nat := 100

set_option maxRecDepth 8192 in
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · rw [show image = Dim990.image by rfl,
        show spaceBound = S_CLAIM by rfl,
        show gammaNumerator = GAMMA_NUM by rfl,
        show gammaDenominator = GAMMA_DEN by rfl]
    exact layout_valid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [show image = Dim990.image by rfl,
        show cycleBound = W_CLAIM by rfl,
        show spaceBound = S_CLAIM by rfl,
        show gammaNumerator = GAMMA_NUM by rfl,
        show gammaDenominator = GAMMA_DEN by rfl]
    exact run_all (by omega) hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
