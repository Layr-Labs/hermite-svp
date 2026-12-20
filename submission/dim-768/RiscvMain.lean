import Submission.Bkz.BkzW2GlobalTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W2GlobalTargets.cfg_w2g_dim768
def n : Nat := 768
def cycleBound : Nat := 104443808276693503627987997618160457246295203714895858209733496170843096204923
def spaceBound : Nat := 2391530223368
def gammaNumerator : Nat := 599453
def gammaDenominator : Nat := 1

/-- Wave-2B 2-stage progressive Balanced-LLL BKZ-64 (`BKZ-40 x 1152` tours ->
`BKZ-64 x 136` tours with nested inner `BKZ-40` + tail-trim preconditioning and
odd+even Cohn–Elkies sphere-packing certificates `d = 2..64` on `ref-dim-1024-99`)
prefix certificate through dim 768. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.Bkz.W2GlobalTargets.cert_w2g_dim768

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
