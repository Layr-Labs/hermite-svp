import Submission.Bkz.BkzW3Targets32
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim224
def n : Nat := 224
def cycleBound : Nat := 115492656338224259735435483364760798762114421199075240009161715751493826164327
def spaceBound : Nat := 2389157576168
def gammaNumerator : Nat := 2409
def gammaDenominator : Nat := 100

/-- Wave-3 Self-Dual Progressive BKZ-89 (`BKZ-32 x 308` -> `BKZ-89 x 75` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=32, b2=64 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 224. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim224

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
