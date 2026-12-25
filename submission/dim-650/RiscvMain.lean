import Submission.W6.W6TargetDim650
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim650.cfg650

def n : Nat := 650
def cycleBound : Nat := 35157831914964301721596357329367015110994686321187122686910510930473680067175
def spaceBound : Nat := 2377143933224
def gammaNumerator : Nat := 3306
def gammaDenominator : Nat := 5

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim650.cycleBound650 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim650.spaceBound650 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim650 in
  unfold spaceBound650 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum650 gammaDen650 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-6.5 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 145`, `b0=44/b1=76/b2=109`, `T = 53` tours, K=95/119 CE SOS, `(4097/4096)^2` radius slack, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 650 (`γ = 3306/5`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim650.cert_w6_dim650

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
