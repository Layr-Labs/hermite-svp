import PrefixCertificate
import Submission.Bkz.BkzCertificate
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Certificate.cfg_dim16_beta8_T81
def n : Nat := 14
def cycleBound : Nat := 17143512339017670924396
def spaceBound : Nat := 470792768
def gammaNumerator : Nat := 391
def gammaDenominator : Nat := 125

/-- Deterministic Primal BKZ-8 (`T = 81`) prefix certificate through dimension 16, restricted to cutoff 14 by `of_le`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Certificate.cert_dim16_beta8_T81.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
