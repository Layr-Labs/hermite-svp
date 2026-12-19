import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim640_b37_t34140
def n : Nat := 640
def cycleBound : Nat :=
  1698311707291547043648010096441308918755211333271616964490954628430393803315
def spaceBound : Nat := 2381244902656
def gammaNumerator : Nat := 5876678
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-37 (`T = 34140`, Blichfeldt 1914 bound) prefix certificate through dimension 640. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim640_b37_t34140

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
