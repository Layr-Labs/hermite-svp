import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim1024_b24_t4760
def n : Nat := 1024
def cycleBound : Nat := 4401324797240750305336115843313101955
def spaceBound : Nat := 2380215040200
def gammaNumerator : Nat := 61982520903793
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-24 (`T = 4760`, Blichfeldt 1914 + Gauss–Seidel `O(k²/β²)` contraction + Poisson `θ₃` Chernoff–Gaussian enumeration bound) prefix certificate through dimension 1024. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim1024_b24_t4760

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
