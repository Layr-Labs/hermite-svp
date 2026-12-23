import DeterministicCertificate
import RiscvArtifact
import Submission.Proof

namespace HermiteSVP.RiscvChallenge

open HermiteSVP.Dim1017

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 1017

def cycleBound : Nat := 17223

def spaceBound : Nat := 331574208

def gammaNumerator : Nat := 12100109525521402613374869617508625396087407734632478174409301491835900605427950670631

def gammaDenominator : Nat := 100

set_option maxRecDepth 8192 in
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · rw [show image = Dim1017.image by rfl,
        show spaceBound = S_CLAIM by rfl,
        show gammaNumerator = GAMMA_NUM by rfl,
        show gammaDenominator = GAMMA_DEN by rfl]
    exact layout_valid hk hkp hpn
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    rw [show image = Dim1017.image by rfl,
        show cycleBound = W_CLAIM by rfl,
        show spaceBound = S_CLAIM by rfl,
        show gammaNumerator = GAMMA_NUM by rfl,
        show gammaDenominator = GAMMA_DEN by rfl]
    exact run_all (by omega) hk hkp hpn basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
