import Submission.Bkz.BkzW3Targets28
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim1024
def n : Nat := 1024
def cycleBound : Nat := 115489354658587954783716732764706360905926489979061379181385178230184698705687
def spaceBound : Nat := 2424674262888
def gammaNumerator : Nat := 3125131
def gammaDenominator : Nat := 1

/-- Wave-3 Self-Dual Progressive BKZ-83 (`BKZ-28 x 7656` -> `BKZ-83 x 1500` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=28, b2=56 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 1024. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim1024

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
