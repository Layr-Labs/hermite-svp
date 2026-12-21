import Submission.Bkz.BkzW3Targets28
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim72
def n : Nat := 72
def cycleBound : Nat := 12703482720583035144616105277080023702110151199200535746571007
def spaceBound : Nat := 2379765675944
def gammaNumerator : Nat := 3118
def gammaDenominator : Nat := 1000

/-- Wave-3 Exact SVP (`dim-72`, Self-Dual SlideDual/DualSlide + Dual-SVP RV64IM engine with b1=28, b2=56 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 72. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim72

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
