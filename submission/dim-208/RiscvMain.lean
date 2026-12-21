import Submission.Bkz.BkzW3Targets32
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim208
def n : Nat := 208
def cycleBound : Nat := 103047757208949272859271124026981819814969932023012721223358098747040883403607
def spaceBound : Nat := 2388312090216
def gammaNumerator : Nat := 1937
def gammaDenominator : Nat := 100

/-- Wave-3 Self-Dual Progressive BKZ-89 (`BKZ-32 x 264` -> `BKZ-89 x 93` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=32, b2=64 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 208. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim208

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
