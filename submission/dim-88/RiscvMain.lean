import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim88_b22_t65
def n : Nat := 88
def cycleBound : Nat := 4145440568163986747906826092
def spaceBound : Nat := 5889082376
def gammaNumerator : Nat := 799
def gammaDenominator : Nat := 50

/-- Deterministic Primal BKZ-22 (`T = 65`, `5.9 Gb` + Gauss–Seidel + Poisson-`θ₃` + Cohn–Elkies `d ≤ 48`) prefix certificate through dimension 88. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_gs_dim88_b22_t65

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
