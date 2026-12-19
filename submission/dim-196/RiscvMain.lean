import PrefixCertificate
import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim208_b24_t3400
def n : Nat := 196
def cycleBound : Nat := 1046733019849179182342363323980713733328211
def spaceBound : Nat := 81321058816
def gammaNumerator : Nat := 630
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-24 (`T = 3400`, Blichfeldt 1914 bound) prefix certificate through dimension 208, restricted to cutoff 196 by `of_le`. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim208_b24_t3400.of_le
    ⟨by decide, by decide⟩ (by decide)

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
