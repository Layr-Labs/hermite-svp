import PrefixCertificate
import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim224_b20_t5288
def n : Nat := 108
def cycleBound : Nat := 249584674041369478368788483646655651
def spaceBound : Nat := 81282895104
def gammaNumerator : Nat := 2065
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-20 (`T = 5288`, Blichfeldt 1914 bound) prefix certificate through dimension 224, restricted to cutoff 108 by `of_le`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim224_b20_t5288.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
