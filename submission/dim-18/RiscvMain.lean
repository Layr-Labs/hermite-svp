import PrefixCertificate
import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim24_b16_t135
def n : Nat := 18
def cycleBound : Nat := 557763047741684719961859052
def spaceBound : Nat := 5861016128
def gammaNumerator : Nat := 2513
def gammaDenominator : Nat := 1000

/-- Deterministic Primal BKZ-16 (`T = 135`, Blichfeldt 1914 bound) prefix certificate through dimension 24, restricted to cutoff 18 by `of_le`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim24_b16_t135.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
