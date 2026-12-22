import PrefixCertificate
import RiscvArtifact
import Submission.BaseCert

/-! Certified RV64IM Hermite-SVP prefix certificate for `dim-114`, derived from our
verified `dim-128` prefix certificate via `RiscvPrefixCertificate.of_le`. -/

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 114

def cycleBound : Nat := 1441000000000000000000000

def spaceBound : Nat := 9230624

def gammaNumerator : Nat := 11000

def gammaDenominator : Nat := 100

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.BaseCert.certificate.of_le ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := rfl

end HermiteSVP.RiscvChallenge
