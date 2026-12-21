import Submission.Bkz.BkzW3Targets32
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim88
def n : Nat := 88
def cycleBound : Nat := 2156400921150617036479992203152402211890175403631217850616409875921051471
def spaceBound : Nat := 2381866713000
def gammaNumerator : Nat := 3400
def gammaDenominator : Nat := 1000

/-- Wave-3 Exact SVP (`dim-88`, Self-Dual SlideDual/DualSlide + Dual-SVP RV64IM engine with b1=32, b2=64 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 88. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim88

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
