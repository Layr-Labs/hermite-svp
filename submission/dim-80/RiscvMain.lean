import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim80_b28_t40
def n : Nat := 80
def cycleBound : Nat := 344034586978722045117253046849133457
def spaceBound : Nat := 5904473352
def gammaNumerator : Nat := 9309
def gammaDenominator : Nat := 1000

/-- Deterministic Primal BKZ-28 (`T = 40`, `5.9 Gb` + Gauss–Seidel + Poisson-`θ₃` + Cohn–Elkies `d ≤ 48`) prefix certificate through dimension 80. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_ce_gs_dim80_b28_t40

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
