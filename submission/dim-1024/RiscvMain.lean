import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim1024_b45_t1608
def n : Nat := 1024
def cycleBound : Nat := 2606590628423927417246424141073191031903562536269757133614353286382080862987
def spaceBound : Nat := 2386928747912
def gammaNumerator : Nat := 4546992842
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-45 (`T = 1608`, Blichfeldt 1914 + Gauss–Seidel `O(k²/β²)` contraction + Poisson `θ₃` Chernoff–Gaussian + position-dependent `detLimbPos` bound) prefix certificate through dimension 1024. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim1024_b45_t1608

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
