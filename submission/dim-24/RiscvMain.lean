import RiscvArtifact
import Submission.Bkz.BkzTargets

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w4_dim24_b24_t1
def n : Nat := 24
def cycleBound : Nat := 476594138289976174818007138059481340
def spaceBound : Nat := 81181516288
def gammaNumerator : Nat := 1021
def gammaDenominator : Nat := 500

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w4_dim24_b24

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
