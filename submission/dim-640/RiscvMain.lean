import Submission.Bkz.BkzW3Targets28
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim640
def n : Nat := 640
def cycleBound : Nat := 20170094261503434992927129234076994243512045180611968243150239231666506864695
def spaceBound : Nat := 2406792829032
def gammaNumerator : Nat := 11548
def gammaDenominator : Nat := 1

/-- Wave-3 Self-Dual Progressive BKZ-83 (`BKZ-28 x 3014` -> `BKZ-83 x 3000` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=28, b2=56 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 640. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim640

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
