import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim64_b8_t905
def n : Nat := 64
def cycleBound : Nat := 10176844517854514945967644282
def spaceBound : Nat := 5858249024
def gammaNumerator : Nat := 14507
def gammaDenominator : Nat := 500

/-- Deterministic Primal BKZ-8 (`T = 905`, Blichfeldt 1914 bound) prefix certificate through dimension 64. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim64_b8_t905

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
