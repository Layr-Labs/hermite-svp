import Submission.Bkz.BkzW2GlobalTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W2GlobalTargets.cfg_w2g_dim256
def n : Nat := 256
def cycleBound : Nat := 212043835343882888087129383680069221992543129341755238390326471237602520771
def spaceBound : Nat := 2381958637320
def gammaNumerator : Nat := 8277
def gammaDenominator : Nat := 100

/-- Wave-2B 2-stage progressive Balanced-LLL BKZ-64 (`BKZ-40 x 144` tours ->
`BKZ-64 x 48` tours with nested inner `BKZ-40` + tail-trim preconditioning and
odd+even Cohn–Elkies sphere-packing certificates `d = 2..64` on `ref-dim-1024-99`)
prefix certificate through dim 256. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W2GlobalTargets.cert_w2g_dim256

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
