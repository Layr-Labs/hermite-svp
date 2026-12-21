import Submission.Bkz.BkzW3Targets28
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim512
def n : Nat := 512
def cycleBound : Nat := 4649193155412546907187308999402437756332097725557262099027913103281310558167
def spaceBound : Nat := 2400882966632
def gammaNumerator : Nat := 1790
def gammaDenominator : Nat := 1

/-- Wave-3 Self-Dual Progressive BKZ-83 (`BKZ-28 x 1936` -> `BKZ-83 x 2000` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=28, b2=56 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 512. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim512

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
