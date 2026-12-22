import Submission.Bkz.BkzW3Targets28
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim384
def n : Nat := 384
def cycleBound : Nat := 166048128957271837077151432026923824653155272864376934084529760066941562311
def spaceBound : Nat := 2398074813736
def gammaNumerator : Nat := 21090
def gammaDenominator : Nat := 100

/-- Wave-3 Self-Dual Progressive BKZ-90 (`BKZ-28 x 701` -> `BKZ-90 x 78` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=28, b2=56, adaptive branch-and-bound CutTree certificates for s=84..90, and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 384. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim384

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
