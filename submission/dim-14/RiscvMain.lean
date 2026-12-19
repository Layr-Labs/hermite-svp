import PrefixCertificate
import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim16_b16_t1
def n : Nat := 14
def cycleBound : Nat := 2863457567365459063617642
def spaceBound : Nat := 5859484480
def gammaNumerator : Nat := 222
def gammaDenominator : Nat := 125

/-- Deterministic Primal BKZ-16 (`T = 1`, Blichfeldt 1914 bound) prefix certificate through dimension 16, restricted to cutoff 14 by `of_le`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim16_b16_t1.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
