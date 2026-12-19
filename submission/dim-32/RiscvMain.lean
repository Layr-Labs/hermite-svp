import RiscvArtifact
import Submission.Bkz.BkzTargets

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w4_dim32_b32_t1
def n : Nat := 32
def cycleBound : Nat := 95695545932817627563663370495931296074346513860145134
def spaceBound : Nat := 81209497344
def gammaNumerator : Nat := 11367
def gammaDenominator : Nat := 5000

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w4_dim32_b32

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
