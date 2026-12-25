import Submission.W6.W6TargetDim768
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim768.cfg768

def n : Nat := 768
def cycleBound : Nat := 55571045987468800213724119262313474964608396689255681290805273655340540034700
def spaceBound : Nat := 2377213838376
def gammaNumerator : Nat := 2132
def gammaDenominator : Nat := 1

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim768.cycleBound768 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim768.spaceBound768 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim768 in
  unfold spaceBound768 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum768 gammaDen768 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-6.5 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 145`, `b0=44/b1=76/b2=109`, `T = 68` tours, K=95/119 CE SOS, `(4097/4096)^2` radius slack, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 768 (`γ = 2132/1`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim768.cert_w6_dim768

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
