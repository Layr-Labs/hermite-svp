import Submission.Bkz.BkzW2GlobalTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W2GlobalTargets.cfg_w2g_dim512
def n : Nat := 512
def cycleBound : Nat := 16020819036708078983521628862993726119269891618270092782968501022281647202595
def spaceBound : Nat := 2386715053832
def gammaNumerator : Nat := 6621
def gammaDenominator : Nat := 1

/-- Wave-2B 2-stage progressive Balanced-LLL BKZ-64 (`BKZ-40 x 528` tours ->
`BKZ-64 x 144` tours with nested inner `BKZ-40` + tail-trim preconditioning and
odd+even Cohn–Elkies sphere-packing certificates `d = 2..64` on `ref-dim-1024-99`)
prefix certificate through dim 512. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W2GlobalTargets.cert_w2g_dim512

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
