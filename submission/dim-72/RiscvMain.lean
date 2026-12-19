import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim72_b32_t30
def n : Nat := 72
def cycleBound : Nat := 646263294817441847124591497580226855470727
def spaceBound : Nat := 5913033736
def gammaNumerator : Nat := 6539
def gammaDenominator : Nat := 1000

/-- Deterministic Primal BKZ-32 (`T = 30`, `5.9 Gb` + Gauss–Seidel + Poisson-`θ₃` + Cohn–Elkies `d ≤ 48`) prefix certificate through dimension 72. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_gs_dim72_b32_t30

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
