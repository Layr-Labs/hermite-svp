import Submission.Bkz.BkzW3Targets28
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim768
def n : Nat := 768
def cycleBound : Nat := 49021666784874148438077631804425899154750775055709736019355060795851333040055
def spaceBound : Nat := 2412746698856
def gammaNumerator : Nat := 74629
def gammaDenominator : Nat := 1

/-- Wave-3 Self-Dual Progressive BKZ-83 (`BKZ-28 x 4334` -> `BKZ-83 x 3000` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=28, b2=56 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 768. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim768

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
