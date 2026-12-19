import RiscvArtifact
import Submission.Bkz.BkzTargets

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w4_dim64_b36_t650
def n : Nat := 64
def cycleBound : Nat := 5138102355283953886740448500832474175095978221665933748412649578861
def spaceBound : Nat := 81274051456
def gammaNumerator : Nat := 2519
def gammaDenominator : Nat := 500

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w4_dim64_b36

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
