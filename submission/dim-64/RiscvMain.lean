import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim64_b24_t573
def n : Nat := 64
def cycleBound : Nat := 1680170924407485386061515006063139002854
def spaceBound : Nat := 5885112640
def gammaNumerator : Nat := 909
def gammaDenominator : Nat := 125

/-- Deterministic Primal BKZ-24 (`T = 573`, Blichfeldt 1914 bound) prefix certificate through dimension 64. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim64_b24_t573

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
