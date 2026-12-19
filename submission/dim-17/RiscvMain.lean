import PrefixCertificate
import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.CoroutineExecution.cfg_dim20_b20_t1
def n : Nat := 17
def cycleBound : Nat := 79228162514264337593543950336
def spaceBound : Nat := 5863300000
def gammaNumerator : Nat := 383
def gammaDenominator : Nat := 200

/-- Deterministic Primal BKZ-20 (`T = 1`, Blichfeldt 1914 bound) prefix certificate through dimension 20, restricted to cutoff 17 by `of_le`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim20_b20_t1.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
