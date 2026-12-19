import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim896_b37_t66912
def n : Nat := 896
def cycleBound : Nat :=
  9136130721615472606125717723417094335871631101836473635495443860392010117195
def spaceBound : Nat := 2382974667008
def gammaNumerator : Nat := 3016220852
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-37 (`T = 66912`, Blichfeldt 1914 bound) prefix certificate through dimension 896. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim896_b37_t66912

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
