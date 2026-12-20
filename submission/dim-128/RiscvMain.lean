import Submission.Bkz.BkzW2GlobalTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W2GlobalTargets.cfg_w2g_dim128
def n : Nat := 128
def cycleBound : Nat := 4483153706786820672677759412616295800849606471116485313801198752633464091
def spaceBound : Nat := 2379594068744
def gammaNumerator : Nat := 950
def gammaDenominator : Nat := 100

/-- Wave-2B 2-stage progressive Balanced-LLL BKZ-64 (`BKZ-40 x 48` tours ->
`BKZ-64 x 24` tours with nested inner `BKZ-40` + tail-trim preconditioning and
odd+even Cohn–Elkies sphere-packing certificates `d = 2..64` on `ref-dim-1024-99`)
prefix certificate through dim 128. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W2GlobalTargets.cert_w2g_dim128

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
