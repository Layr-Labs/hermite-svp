import Submission.Bkz.BkzW2Targets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W2Targets.cfg_w2_dim64
def n : Nat := 64
def cycleBound : Nat := 585146242256090104812842935235359976039097186876929674214950797
def spaceBound : Nat := 5939962568
def gammaNumerator : Nat := 295191
def gammaDenominator : Nat := 100000

/-- Wave-3 k0-Shifted-Threshold Balanced-LLL 2-stage preconditioned exact SVP
(BKZ-40 -> Balanced-LLL Trim -> Exact SVP-64, 311,053x lower W than Wave 2B,
zero RV64IM bytecode change) prefix certificate through dim 64. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W2Targets.cert_w2_svp_dim64

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
