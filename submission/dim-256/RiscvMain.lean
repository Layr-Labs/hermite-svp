import Submission.W4.W4TargetDim256
import RiscvArtifact

set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W4.Program.w4Image HermiteSVP.W4.TargetDim256.w4_dim256 HermiteSVP.W4.TargetDim256.esc_dim256
def n : Nat := 256
def cycleBound : Nat := 15382245474805894748455248245009251673894524708911336386916402842653296169642
def spaceBound : Nat := 2390897379560
def gammaNumerator : Nat := 3760
def gammaDenominator : Nat := 100

/-- Wave-4 Parabolic-Cancellation Slide-87 (32/64/87, Pure Slide, 7.4x lower W) RV64IM prefix certificate through dim 256. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.W4.TargetDim256.cert_w4_dim256

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

end HermiteSVP.RiscvChallenge
