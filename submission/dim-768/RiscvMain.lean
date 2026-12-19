import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim768_b37_t49152
def n : Nat := 768
def cycleBound : Nat :=
  4225800647521159172424242834894135014910074108028439637916731269201030813707
def spaceBound : Nat := 2382118669056
def gammaNumerator : Nat := 133088877
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-37 (`T = 49152`, Blichfeldt 1914 bound) prefix certificate through dimension 768. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim768_b37_t49152

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
