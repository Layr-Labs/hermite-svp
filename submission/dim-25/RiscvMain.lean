import PrefixCertificate
import RiscvArtifact
import Submission.BaseCert

/-! Certified RV64IM Hermite-SVP prefix certificate for `dim-25`, derived from our
verified `dim-32` prefix certificate via `RiscvPrefixCertificate.of_le`. -/

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 25

def cycleBound : Nat := 5350000000000000000000000000000000000

def spaceBound : Nat := 455200

def gammaNumerator : Nat := 2229117

def gammaDenominator : Nat := 1000000

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.BaseCert.certificate.of_le ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := rfl

end HermiteSVP.RiscvChallenge
