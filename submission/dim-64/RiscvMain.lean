import Submission.Bkz.BkzW2Targets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W2Targets.cfg_w2_dim64
def n : Nat := 64
def cycleBound : Nat := 182011218583419911792568870476231161745888679213762786975681100594621
def spaceBound : Nat := 5939962568
def gammaNumerator : Nat := 295191
def gammaDenominator : Nat := 100000

/-- Wave-2B 2-stage preconditioned exact SVP (`BKZ-40 → Balanced-LLL Trim → Exact SVP-64`
with formally verified odd+even Cohn–Elkies sphere-packing certificates `d = 2..64` and
Balanced-LLL Jacobi-theta Chernoff bounds on `ref-dim-256-99`) prefix certificate through dim 64. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W2Targets.cert_w2_svp_dim64

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
