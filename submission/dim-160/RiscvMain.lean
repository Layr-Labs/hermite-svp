import Submission.Bkz.BkzW3Targets32
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim160
def n : Nat := 160
def cycleBound : Nat := 113686116580952016533857037466949958954923628372535285501155848233330467615335
def spaceBound : Nat := 2385967508008
def gammaNumerator : Nat := 998
def gammaDenominator : Nat := 100

/-- Wave-3 Self-Dual Progressive BKZ-90 (`BKZ-32 x 176` -> `BKZ-90 x 23` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=32, b2=64 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 160. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim160

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
