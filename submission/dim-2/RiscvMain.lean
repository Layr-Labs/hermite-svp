import PrefixCertificate
import Submission.Bkz.BkzCertificate
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Certificate.cfg_dim4_beta4_T1
def n : Nat := 2
def cycleBound : Nat := 56392931679990097728
def spaceBound : Nat := 469968448
def gammaNumerator : Nat := 1249
def gammaDenominator : Nat := 1000

/-- Deterministic Primal BKZ-4 (`T = 1`, Blichfeldt 1914 bound) prefix certificate through
dimension 4, restricted to cutoff 2 by `RiscvPrefixCertificate.of_le` with identical budgets. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Certificate.cert_blich_dim4_beta4_T1.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
