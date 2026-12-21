import Submission.Bkz.BkzW3Targets28
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim80
def n : Nat := 80
def cycleBound : Nat := 276266537086221103328317815129201714180817706449928377546600697815
def spaceBound : Nat := 2380713678248
def gammaNumerator : Nat := 3267
def gammaDenominator : Nat := 1000

/-- Wave-3 Exact SVP (`dim-80`, Self-Dual SlideDual/DualSlide + Dual-SVP RV64IM engine with b1=28, b2=56 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 80. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim80

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
