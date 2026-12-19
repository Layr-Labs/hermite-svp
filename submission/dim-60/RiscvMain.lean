import Submission.Bkz.BkzW2Targets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W2Targets.cfg_w2_dim60
def n : Nat := 60
def cycleBound : Nat := 439618064923694837896511580579044468060786001383504872140454053
def spaceBound : Nat := 5925940040
def gammaNumerator : Nat := 28717
def gammaDenominator : Nat := 10000

/-- Wave-2B 2-stage preconditioned exact SVP (`BKZ-40 → Balanced-LLL Trim → Exact SVP-60`
with formally verified odd+even Cohn–Elkies sphere-packing certificates `d = 2..64` and
Balanced-LLL Jacobi-theta Chernoff bounds on `ref-dim-256-99`) prefix certificate through dim 60. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W2Targets.cert_w2_svp_dim60

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
