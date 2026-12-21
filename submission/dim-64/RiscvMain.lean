import Submission.Bkz.BkzW3Targets64
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim64
def n : Nat := 64
def cycleBound : Nat := 7486461837122764471418903906832800931850162599944112743
def spaceBound : Nat := 2379000201128
def gammaNumerator : Nat := 2967
def gammaDenominator : Nat := 1000

/-- Wave-3 Exact SVP (`dim-64`, Self-Dual SlideDual/DualSlide + Dual-SVP RV64IM engine with b1=32, b2=32 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 64. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim64

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
