import Submission.W6.W6TargetDim640
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim640.cfg640

def n : Nat := 640
def cycleBound : Nat := 112320915414788649916090547377150787261087348670587614271925920962629152814950
def spaceBound : Nat := 2377142931624
def gammaNumerator : Nat := 3493
def gammaDenominator : Nat := 10

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim640.cycleBound640 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim640.spaceBound640 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim640 in
  unfold spaceBound640 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum640 gammaDen640 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-8 4-Level Dual-Precision FP128 Dm-2HKZ Pure Primal BKZ (`β = 165`, `b0=52/b1=96/b2=125`, `T = 31` tours, Exact Rational Bellman-Farkas DP + Zero-Remainder CE180 SOS + Exact Shrink Recurrence, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 640 (`γ = 3493/10`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim640.cert_w6_dim640

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
