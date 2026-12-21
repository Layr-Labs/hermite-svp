import Submission.Bkz.BkzW2GlobalTargets
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image
def n : Nat := 1024
def cycleBound : Nat := 46159968616613355552292085602648534800670373455954655906515546591412634753155
def spaceBound : Nat := 2398216913352
def gammaNumerator : Nat := 26585353
def gammaDenominator : Nat := 1

/-- 3-Set Poisson-Ball + Cauchy–Schwarz 2-stage progressive Balanced-LLL BKZ-67
(`BKZ-40 x 2400` tours -> `BKZ-67 x 900` tours with nested inner `BKZ-40` + tail-trim
preconditioning and odd+even Cohn–Elkies sphere-packing certificates `d = 2..72` on
`ref-dim-1024-99`) prefix certificate through dim 1024. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  have hImg : image = HermiteSVP.Bkz.Program.bkzImage HermiteSVP.Bkz.W2GlobalTargets.cfg_w2g_dim1024 := by
    rfl
  rw [hImg]
  exact HermiteSVP.Bkz.W2GlobalTargets.cert_w2g_dim1024

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
