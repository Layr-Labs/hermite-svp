import Submission.Bkz.BkzTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.Targets.cfg_dim1024_b37_t87384
def n : Nat := 1024
def cycleBound : Nat :=
  17811628557513678795533028488223869645250287870729826177701297363580579277595
def spaceBound : Nat := 2383903376320
def gammaNumerator : Nat := 68309276178
def gammaDenominator : Nat := 1

/-- Deterministic Primal BKZ-37 (`T = 87384`, Blichfeldt 1914 bound) prefix certificate through dimension 1024. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.Targets.cert_blich_dim1024_b37_t87384

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
