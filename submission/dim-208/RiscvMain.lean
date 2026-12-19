import RiscvArtifact
import Submission.Bkz.BkzTargets

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_w4_dim208_b28_t4100
def n : Nat := 208
def cycleBound : Nat := 111973915450372576871116830198221828705541778940911
def spaceBound : Nat := 81376249088
def gammaNumerator : Nat := 1862
def gammaDenominator : Nat := 5

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_w4_dim208_b28

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
