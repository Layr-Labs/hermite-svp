import Submission.Bkz.BkzCoroutineExecution
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.CoroutineExecution.cfg_dim20_b20_t1
def n : Nat := 20
def cycleBound : Nat := 79228162514264337593543950336
def spaceBound : Nat := 5863300000
def gammaNumerator : Nat := 1201
def gammaDenominator : Nat := 500

/-- One fixed RV64IM image solves every admitted actual dimension and precision through 20
via deterministic Primal BKZ-20 (`T = 1`, native `δ = 99/100` LLL + exact integer SVP enumeration
+ unimodular Euclidean insertion). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.CoroutineExecution.certificate_dim20_b20_t1

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
