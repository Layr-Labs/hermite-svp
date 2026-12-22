import Submission.Bkz.BkzW3Targets28
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim1024
def n : Nat := 1024
def cycleBound : Nat := 114098881916439804559236797486729645576292366096705092130599020169217143926071
def spaceBound : Nat := 2432911047080
def gammaNumerator : Nat := 1472518
def gammaDenominator : Nat := 1

/-- Wave-3 Self-Dual Progressive BKZ-90 (`BKZ-28 x 7656` -> `BKZ-90 x 470` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=28, b2=56, adaptive branch-and-bound CutTree certificates for s=84..90, and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 1024. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim1024

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
