import PrefixCertificate
import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim160_b24_t2232
def n : Nat := 139
def cycleBound : Nat := 313114460797155997342374113799356783758995
def spaceBound : Nat := 81282158336
def gammaNumerator : Nat := 1413
def gammaDenominator : Nat := 10

/-- Deterministic Primal BKZ-24 (`T = 2232`, Blichfeldt 1914 bound) prefix certificate through dimension 160, restricted to cutoff 139 by `of_le`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim160_b24_t2232.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
