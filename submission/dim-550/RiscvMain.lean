import Submission.W6.W6TargetDim550
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim550.cfg550

def n : Nat := 550
def cycleBound : Nat := 15858777015218601594007292453346517386257659125597521160830986486127072115800
def spaceBound : Nat := 2377120836264
def gammaNumerator : Nat := 19543
def gammaDenominator : Nat := 100

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim550.cycleBound550 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim550.spaceBound550 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim550 in
  unfold spaceBound550 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum550 gammaDen550 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-7 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 155`, `b0=52/b1=96/b2=125`, `T = 37` tours, Lovász-HKZ-Tail/Drop + `S_(s/2)`-Cut + Shared-Box DW5, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 550 (`γ = 19543/100`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim550.cert_w6_dim550

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
