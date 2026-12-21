import Submission.Bkz.BkzW3Targets32
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim320
def n : Nat := 320
def cycleBound : Nat := 114956269313919314502665185952468421396528601495621058561512217502589279700535
def spaceBound : Nat := 2393853237672
def gammaNumerator : Nat := 9299
def gammaDenominator : Nat := 100

/-- Wave-3 Self-Dual Progressive BKZ-88 (`BKZ-32 x 594` -> `BKZ-88 x 180` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=32, b2=64 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 320. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim320

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
