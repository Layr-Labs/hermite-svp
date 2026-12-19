import RiscvArtifact
import Submission.Bkz.BkzTargets

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim256_b36_t3770
def n : Nat := 256
def cycleBound : Nat := 6589265748027786453888422312402929291049565680711659755687918526569477
def spaceBound : Nat := 1200480535680
def gammaNumerator : Nat := 565
def gammaDenominator : Nat := 1

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim256_b36_t3770

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
