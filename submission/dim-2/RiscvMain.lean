import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 37

def spaceBound : Nat := 3488

def gammaNumerator : Nat := 8831390687

def gammaDenominator : Nat := 24393594

/-- One 29-instruction loop-free image covers all admitted dimensions and encodings up to `dim-2`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  constructor
  · unfold DimensionLayoutValid
    interval_cases p <;> interval_cases k <;> decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have himg : image = CenteredMod2D.image := rfl
    have hS : spaceBound = CenteredMod2D.spaceBits := rfl
    have hgn : gammaNumerator = gn := rfl
    have hgd : gammaDenominator = gd := rfl
    have hk2 : k ≤ 2 := hkp.trans hpn
    rw [himg, hS, hgn, hgd]
    interval_cases k
    · obtain ⟨ok, out, cyc⟩ := CenteredMod2D.run_dim1 (W := cycleBound) hkp hpn (by decide) basis input
      exact ⟨ok, out ▸ dim1_short hkp hpn basis input, cyc⟩
    · have hp2 : p = 2 := by omega
      subst hp2
      exact CenteredMod2D.run_dim2 (W := cycleBound) (by decide) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
