import DeterministicCertificate
import RiscvArtifact
import Submission.Copy
import Submission.FirstColumn

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 3

def cycleBound : Nat := 69

def spaceBound : Nat := 4800

def gammaNumerator : Nat := 3422058283

def gammaDenominator : Nat := 964715

/-- One 58-instruction loop-free image covers all admitted dimensions and encodings up to `dim-3`. -/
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
    have hk3 : k ≤ 3 := hkp.trans hpn
    have himg : image = CenteredMod3D.image := rfl
    have hS : spaceBound = CenteredMod3D.spaceBits := rfl
    have hgn : gammaNumerator = gn := rfl
    have hgd : gammaDenominator = gd := rfl
    rw [himg, hS, hgn, hgd]
    interval_cases k
    · obtain ⟨ok, out, cyc⟩ := CenteredMod3D.run_dim1 (W := cycleBound) hkp hpn (by decide) basis input
      exact ⟨ok, out ▸ dim1_short hkp hpn basis input, cyc⟩
    · exact CenteredMod3D.run_dim2 (W := cycleBound) hkp hpn (by decide) basis input
    · have hp3 : p = 3 := by omega
      subst hp3
      exact CenteredMod3D.run_dim3 (W := cycleBound) (by decide) basis input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
