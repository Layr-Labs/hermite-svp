import Submission.Bkz.BkzW3Targets28
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim448
def n : Nat := 448
def cycleBound : Nat := 462561848168425855800614712005267710845517077468308929794213160647631148615
def spaceBound : Nat := 2401548777256
def gammaNumerator : Nat := 50943
def gammaDenominator : Nat := 100

/-- Wave-3 Self-Dual Progressive BKZ-90 (`BKZ-28 x 957` -> `BKZ-90 x 106` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=28, b2=56, adaptive branch-and-bound CutTree certificates for s=84..90, and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 448. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim448

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
