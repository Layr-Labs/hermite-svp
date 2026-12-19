import Submission.Bkz.BkzW2Targets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W2Targets.cfg_w2_dim50
def n : Nat := 50
def cycleBound : Nat := 80809615020063793907397903532107622419413249442025639403893667
def spaceBound : Nat := 5898079944
def gammaNumerator : Nat := 26595
def gammaDenominator : Nat := 10000

/-- Wave-2B 2-stage preconditioned exact SVP (`BKZ-40 → Balanced-LLL Trim → Exact SVP-50`
with formally verified odd+even Cohn–Elkies sphere-packing certificates `d = 2..64` and
Balanced-LLL Jacobi-theta Chernoff bounds on `ref-dim-256-99`) prefix certificate through dim 50. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W2Targets.cert_w2_svp_dim50

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
