import PrefixCertificate
import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim192_b24_t3208
def n : Nat := 173
def cycleBound : Nat := 777322201746679827862906143099525770273363
def spaceBound : Nat := 81308546432
def gammaNumerator : Nat := 381
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-24 (`T = 3208`, Blichfeldt 1914 bound) prefix certificate through dimension 192, restricted to cutoff 173 by `of_le`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim192_b24_t3208.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
