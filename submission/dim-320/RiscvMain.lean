import Submission.W6.W6TargetDim320
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim320.cfg320

def n : Nat := 320
def cycleBound : Nat := 106248789063963671429038163616952665665954935187679735126192847171709665336425
def spaceBound : Nat := 2377075795368
def gammaNumerator : Nat := 26301
def gammaDenominator : Nat := 1000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim320.cycleBound320 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim320.spaceBound320 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim320 in
  unfold spaceBound320 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum320 gammaDen320 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-6 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 146`, `b0=44/b1=76/b2=109`, `T = 11` tours, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 320 (`γ = 26301/1000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim320.cert_w6_dim320

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
