import Submission.Bkz.BkzW3Targets32
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim256
def n : Nat := 256
def cycleBound : Nat := 113491563614820682572624637200228288716013213561400683166168194019977305853463
def spaceBound : Nat := 2390848744680
def gammaNumerator : Nat := 3735
def gammaDenominator : Nat := 100

/-- Wave-3 Self-Dual Progressive BKZ-89 (`BKZ-32 x 396` -> `BKZ-89 x 40` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=32, b2=64 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 256. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim256

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
