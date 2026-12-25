import Submission.W6.W6TargetDim480
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim480.cfg480

def n : Nat := 480
def cycleBound : Nat := 92688030058087357774205052703406348312385041558421181728108995512271321094250
def spaceBound : Nat := 2377106976168
def gammaNumerator : Nat := 602
def gammaDenominator : Nat := 5

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim480.cycleBound480 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim480.spaceBound480 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim480 in
  unfold spaceBound480 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum480 gammaDen480 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-6.5 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 146`, `b0=44/b1=76/b2=109`, `T = 30` tours, K=95/119 CE SOS, `(4097/4096)^2` radius slack, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 480 (`γ = 602/5`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim480.cert_w6_dim480

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
