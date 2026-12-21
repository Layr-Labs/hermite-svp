import PrefixCertificate
import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim128_b20_t1485
def n : Nat := 105
def cycleBound : Nat := 13112345726641924555170020219644656
def spaceBound : Nat := 81228354176
def gammaNumerator : Nat := 358
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-20 (`T = 1485`) prefix certificate through dimension 128, restricted to cutoff 105 by `of_le`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim128_b20_t1485.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
