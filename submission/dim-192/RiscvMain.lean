import Submission.Bkz.BkzW3Targets32
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim192
def n : Nat := 192
def cycleBound : Nat := 91892333926261673422142085274157691188044447034867860762995253393619174965335
def spaceBound : Nat := 2387466669800
def gammaNumerator : Nat := 1558
def gammaDenominator : Nat := 100

/-- Wave-3 Self-Dual Progressive BKZ-89 (`BKZ-32 x 242` -> `BKZ-89 x 118` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=32, b2=64 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 192. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim192

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
