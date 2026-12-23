import PrefixCertificate
import RiscvArtifact
import Submission.BaseCert

/-! Certified RV64IM Hermite-SVP prefix certificate for `dim-483`, derived from our
verified `dim-512` prefix certificate via `RiscvPrefixCertificate.of_le`. -/

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 483

def cycleBound : Nat := 308000000000000000000000000000

def spaceBound : Nat := 425460000

def gammaNumerator : Nat := 170000000

def gammaDenominator : Nat := 1

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.BaseCert.certificate.of_le ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := rfl

end HermiteSVP.RiscvChallenge
