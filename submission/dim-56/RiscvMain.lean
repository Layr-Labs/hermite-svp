import Submission.Bkz.BkzW2Targets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W2Targets.cfg_w2_dim56
def n : Nat := 56
def cycleBound : Nat := 199452118939956196586220335394902692237263791073999744540816513
def spaceBound : Nat := 5913579976
def gammaNumerator : Nat := 27891
def gammaDenominator : Nat := 10000

/-- Wave-2B 2-stage preconditioned exact SVP (`BKZ-40 → Balanced-LLL Trim → Exact SVP-56`
with formally verified odd+even Cohn–Elkies sphere-packing certificates `d = 2..64` and
Balanced-LLL Jacobi-theta Chernoff bounds on `ref-dim-256-99`) prefix certificate through dim 56. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W2Targets.cert_w2_svp_dim56

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
