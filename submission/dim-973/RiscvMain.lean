import DeterministicCertificate
import RiscvArtifact
import Submission.Proof

namespace HermiteSVP.RiscvChallenge

open HermiteSVP.Dim973

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 973

def cycleBound : Nat := 17223

def spaceBound : Nat := 303529664

def gammaNumerator : Nat := 5779034574782834457115164994017578869557410313024094876650993120379081397733110612

def gammaDenominator : Nat := 100

set_option maxRecDepth 8192 in
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · rw [show image = Dim973.image by rfl,
        show spaceBound = S_CLAIM by rfl,
        show gammaNumerator = GAMMA_NUM by rfl,
        show gammaDenominator = GAMMA_DEN by rfl]
    exact layout_valid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [show image = Dim973.image by rfl,
        show cycleBound = W_CLAIM by rfl,
        show spaceBound = S_CLAIM by rfl,
        show gammaNumerator = GAMMA_NUM by rfl,
        show gammaDenominator = GAMMA_DEN by rfl]
    exact run_all (by omega) hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
