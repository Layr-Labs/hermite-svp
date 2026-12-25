import Submission.W6.W6TargetDim960
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim960.cfg960

def n : Nat := 960
def cycleBound : Nat := 75379885954856205061211176678502638989455497340389947893969438620039218564875
def spaceBound : Nat := 2377357865640
def gammaNumerator : Nat := 16911
def gammaDenominator : Nat := 1

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim960.cycleBound960 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim960.spaceBound960 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim960 in
  unfold spaceBound960 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum960 gammaDen960 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-6 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 144`, `b0=44/b1=76/b2=109`, `T = 95` tours, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 960 (`γ = 16911/1`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim960.cert_w6_dim960

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
