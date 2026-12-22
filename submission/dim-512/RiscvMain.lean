import Submission.Bkz.BkzW3Targets28
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim512
def n : Nat := 512
def cycleBound : Nat := 1103110145814422113437749878832498594414468438809447757838704496819018322695
def spaceBound : Nat := 2405014876456
def gammaNumerator : Nat := 1233
def gammaDenominator : Nat := 1

/-- Wave-3 Self-Dual Progressive BKZ-90 (`BKZ-28 x 1936` -> `BKZ-90 x 135` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=28, b2=56, adaptive branch-and-bound CutTree certificates for s=84..90, and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 512. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim512

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
