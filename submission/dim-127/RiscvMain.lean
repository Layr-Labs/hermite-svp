import PrefixCertificate
import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim128_b16_t2672
def n : Nat := 127
def cycleBound : Nat := 43121638802726313713641153109435
def spaceBound : Nat := 81203379328
def gammaNumerator : Nat := 769
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-16 (`T = 2672`) prefix certificate through dimension 128, restricted to cutoff 127 by `of_le`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_dim128_b16_t2672.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
