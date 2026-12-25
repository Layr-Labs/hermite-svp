import Submission.W6.W6TargetDim160
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim160.cfg160

def n : Nat := 160
def cycleBound : Nat := 2530015925762939610938859066243883100280634183043482352861141389353721959025
def spaceBound : Nat := 2377064306088
def gammaNumerator : Nat := 5407
def gammaDenominator : Nat := 1000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim160.cycleBound160 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim160.spaceBound160 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim160 in
  unfold spaceBound160 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum160 gammaDen160 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-6 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 146`, `b0=44/b1=76/b2=109`, `T = 3` tours, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 160 (`γ = 5407/1000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim160.cert_w6_dim160

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
