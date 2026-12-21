import PrefixCertificate
import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim128_b8_t4023
def n : Nat := 101
def cycleBound : Nat := 64879500917788203940473507254634
def spaceBound : Nat := 81168224384
def gammaNumerator : Nat := 12227
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-8 (`T = 4023`) prefix certificate through dimension 128, restricted to cutoff 101 by `of_le`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim128_b8_t4023.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
