import Submission.Bkz.BkzW3Targets28
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim896
def n : Nat := 896
def cycleBound : Nat := 89878880574313921403905407248370506945031863933907611494390487936573960107959
def spaceBound : Nat := 2418682800232
def gammaNumerator : Nat := 482778
def gammaDenominator : Nat := 1

/-- Wave-3 Self-Dual Progressive BKZ-83 (`BKZ-28 x 5874` -> `BKZ-83 x 2500` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=28, b2=56 and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 896. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim896

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
