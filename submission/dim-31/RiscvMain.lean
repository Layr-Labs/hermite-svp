import PrefixCertificate
import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim32_b12_t192
def n : Nat := 31
def cycleBound : Nat := 1062557229111222377348048905
def spaceBound : Nat := 5859098432
def gammaNumerator : Nat := 2001
def gammaDenominator : Nat := 500

/-- Deterministic Primal BKZ-12 (`T = 192`, Blichfeldt 1914 bound) prefix certificate through dimension 32, restricted to cutoff 31 by `of_le`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim32_b12_t192.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
