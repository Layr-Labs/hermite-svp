import RiscvArtifact
import Submission.Bkz.BkzTargets

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w4_dim192_b36_t2800
def n : Nat := 192
def cycleBound : Nat := 595199986066810394866076110651366300541049738247787603395136261204411
def spaceBound : Nat := 81483966848
def gammaNumerator : Nat := 1157
def gammaDenominator : Nat := 10

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w4_dim192_b36

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
