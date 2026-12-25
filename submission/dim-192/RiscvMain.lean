import Submission.W6.W6TargetDim192
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim192.cfg192

def n : Nat := 192
def cycleBound : Nat := 13032335391680616883891645144411783436673112408392497845589962504445235218375
def spaceBound : Nat := 2377067390376
def gammaNumerator : Nat := 3877
def gammaDenominator : Nat := 500

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim192.cycleBound192 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim192.spaceBound192 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim192 in
  unfold spaceBound192 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum192 gammaDen192 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-6 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 146`, `b0=44/b1=76/b2=109`, `T = 5` tours, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 192 (`γ = 3877/500`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim192.cert_w6_dim192

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
