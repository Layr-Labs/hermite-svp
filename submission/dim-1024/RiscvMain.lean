import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim1024_b38_t1880
def n : Nat := 1024
def cycleBound : Nat := 167775929491513432358826547169150684940255899470703380257075
def spaceBound : Nat := 2384250064968
def gammaNumerator : Nat := 46743083552
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-38 (`T = 1880`, Blichfeldt 1914 + Gauss–Seidel `O(k²/β²)` contraction + Poisson `θ₃` Chernoff–Gaussian + position-dependent `detLimbPos` bound) prefix certificate through dimension 1024. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim1024_b38_t1880

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
