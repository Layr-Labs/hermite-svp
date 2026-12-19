import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim64_b16_t628
def n : Nat := 64
def cycleBound : Nat := 7348500318273567924220472733
def spaceBound : Nat := 5868797248
def gammaNumerator : Nat := 4527
def gammaDenominator : Nat := 400

/-- Deterministic Primal BKZ-16 (`T = 628`, Blichfeldt 1914 bound) prefix certificate through dimension 64. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim64_b16_t628

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
