import Submission.W6.W6TargetDim200
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim200.cfg200

def n : Nat := 200
def cycleBound : Nat := 2556555220311796463510943590462809151796942934696148029388951867209719882375
def spaceBound : Nat := 2377067792808
def gammaNumerator : Nat := 4081
def gammaDenominator : Nat := 500

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim200.cycleBound200 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim200.spaceBound200 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim200 in
  unfold spaceBound200 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum200 gammaDen200 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-6.5 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 146`, `b0=44/b1=76/b2=109`, `T = 5` tours, K=95/119 CE SOS, `(4097/4096)^2` radius slack, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 200 (`γ = 4081/500`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim200.cert_w6_dim200

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
