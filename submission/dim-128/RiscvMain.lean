import Submission.Bkz.BkzW3Targets32
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim128
def n : Nat := 128
def cycleBound : Nat := 103613717468695593393599934251122501754346220335996942328809181885785900615927
def spaceBound : Nat := 2384239760680
def gammaNumerator : Nat := 656
def gammaDenominator : Nat := 100

/-- Wave-3 Self-Dual Progressive BKZ-90 (`BKZ-32 x 132` -> `BKZ-90 x 54` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=32, b2=64 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 128. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim128

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
