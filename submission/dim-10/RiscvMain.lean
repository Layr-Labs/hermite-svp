import PrefixCertificate
import Submission.Bkz.BkzCertificate
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Certificate.cfg_dim12_beta12_T1
def n : Nat := 10
def cycleBound : Nat := 4261051269352479046460
def spaceBound : Nat := 471800384
def gammaNumerator : Nat := 203
def gammaDenominator : Nat := 125

/-- Deterministic Primal BKZ-12 (`T = 1`, Blichfeldt 1914 bound) prefix certificate through dimension 12, restricted to cutoff 10 by `of_le`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Certificate.cert_blich_dim12_beta12_T1.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
