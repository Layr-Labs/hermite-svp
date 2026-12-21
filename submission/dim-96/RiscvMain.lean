import Submission.Bkz.BkzW3Targets32
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim96
def n : Nat := 96
def cycleBound : Nat := 92284327513684367059853343538124164911047228686850379841481457283352277113431
def spaceBound : Nat := 2382512154664
def gammaNumerator : Nat := 4376
def gammaDenominator : Nat := 1000

/-- Wave-3 Self-Dual Progressive BKZ-90 (`BKZ-32 x 88` -> `BKZ-90 x 160` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=32, b2=64 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 96. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim96

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
