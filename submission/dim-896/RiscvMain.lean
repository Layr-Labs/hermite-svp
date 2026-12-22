import Submission.Bkz.BkzW3Targets28
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W3Targets.cfg_w3_dim896
def n : Nat := 896
def cycleBound : Nat := 44855692910115009226925045571108281627226435881352235212461493261799409294615
def spaceBound : Nat := 2425895996712
def gammaNumerator : Nat := 250050
def gammaDenominator : Nat := 1

/-- Wave-3 Self-Dual Progressive BKZ-90 (`BKZ-28 x 5874` -> `BKZ-90 x 370` via nested Level-2 SlideDual/DualSlide + Dual-SVP RV64IM coroutine with b1=28, b2=56, adaptive branch-and-bound CutTree certificates for s=84..90, and Airy-zero Cohn–Elkies certificates d = 1..96) prefix certificate through dim 896. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W3Targets.cert_w3_dim896

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
