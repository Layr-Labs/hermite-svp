import PrefixCertificate
import Submission.Bkz.BkzCertificate
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Certificate.cfg_dim8_beta8_T1
def n : Nat := 6
def cycleBound : Nat := 112785970550026440668
def spaceBound : Nat := 470753344
def gammaNumerator : Nat := 363
def gammaDenominator : Nat := 250

/-- Deterministic Primal BKZ-8 (`T = 1`, Blichfeldt 1914 bound) prefix certificate through dimension 8, restricted to cutoff 6 by `of_le`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Certificate.cert_blich_dim8_beta8_T1.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
