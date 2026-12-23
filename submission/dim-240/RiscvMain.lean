import DeterministicCertificate
import OutputCapacity
import PrefixCertificate
import RiscvArtifact
import Submission.Main256

/-!
# Certified RV64IM Fixed-Point 3-Level Self-Dual `SlideDual-120` Hermite-SVP Solver (`dim-240`)

The full `n = 256` certificate (`Submission/Main256.lean`) is specialised to `n = 240` through the
official `RiscvPrefixCertificate.of_le` helper (same program, budgets and encodings).
-/

set_option autoImplicit false

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 240

def cycleBound : Nat := 231443875147760851571986278824070082736007512635795015383155144837927098807

def spaceBound : Nat := 83837536

def gammaNumerator : Nat := 1863

def gammaDenominator : Nat := 100

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  RiscvPrefixCertificate.of_le
    (HermiteSVP.RiscvChallenge256.certificate :
      RiscvPrefixCertificate 256 image cycleBound spaceBound gammaNumerator gammaDenominator)
    (by unfold SupportedDimension n; decide) (by unfold n; decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
