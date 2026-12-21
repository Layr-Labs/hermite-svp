import Submission.Bkz.BkzW3Targets32
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim400
def n : Nat := 400
def cycleBound : Nat := 115613249784137899589264251976864986451631544657721168437636916746296964380375
def spaceBound : Nat := 2397989829032
def gammaNumerator : Nat := 28443
def gammaDenominator : Nat := 100

/-- Wave-3 Self-Dual Progressive BKZ-88 (`BKZ-32 x 924` -> `BKZ-88 x 50` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=32, b2=64 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 400. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim400

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
