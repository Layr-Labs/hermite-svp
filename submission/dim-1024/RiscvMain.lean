import Submission.Bkz.BkzW2GlobalTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W2GlobalTargets.cfg_w2g_dim1024
def n : Nat := 1024
def cycleBound : Nat := 105509224589055193199532884771036834526172626225211845430812535765057689251555
def spaceBound : Nat := 2395840700616
def gammaNumerator : Nat := 52034124
def gammaDenominator : Nat := 1

/-- Wave-2B 2-stage progressive Balanced-LLL BKZ-63 (`BKZ-40 x 1400` tours ->
`BKZ-63 x 520` tours with nested inner `BKZ-40` + tail-trim preconditioning and
odd+even Cohn–Elkies sphere-packing certificates `d = 2..64` on `ref-dim-1024-99`)
prefix certificate through dim 1024. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W2GlobalTargets.cert_w2g_dim1024

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
