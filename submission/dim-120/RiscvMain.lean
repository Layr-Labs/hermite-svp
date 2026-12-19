import PrefixCertificate
import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim128_b24_t1760
def n : Nat := 120
def cycleBound : Nat := 126493607631616907893906244544737788239211
def spaceBound : Nat := 81258260608
def gammaNumerator : Nat := 1307
def gammaDenominator : Nat := 25

/-- Deterministic Primal BKZ-24 (`T = 1760`, Blichfeldt 1914 bound) prefix certificate through dimension 128, restricted to cutoff 120 by `of_le`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim128_b24_t1760.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
