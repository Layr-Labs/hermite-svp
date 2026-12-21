import PrefixCertificate
import RiscvArtifact
import Submission.BaseCert

/-! Certified RV64IM Hermite-SVP prefix certificate for `dim-22`, derived from our
verified `dim-24` prefix certificate via `RiscvPrefixCertificate.of_le`. -/

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 22

def cycleBound : Nat := 4700000000000000000000000

def spaceBound : Nat := 305952

def gammaNumerator : Nat := 2001801

def gammaDenominator : Nat := 1000000

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.BaseCert.certificate.of_le ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := rfl

end HermiteSVP.RiscvChallenge
