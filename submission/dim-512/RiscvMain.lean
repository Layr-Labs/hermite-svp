import Submission.W6.W6TargetDim512
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim512.cfg512

def n : Nat := 512
def cycleBound : Nat := 114178730133243374745993367824724172006212350985293952476879879059056478616350
def spaceBound : Nat := 2377114554536
def gammaNumerator : Nat := 10984
def gammaDenominator : Nat := 100

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim512.cycleBound512 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim512.spaceBound512 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim512 in
  unfold spaceBound512 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum512 gammaDen512 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-8 4-Level Dual-Precision FP128 Dm-2HKZ Pure Primal BKZ (`β = 165`, `b0=52/b1=96/b2=125`, `T = 43` tours, Exact Rational Bellman-Farkas DP + Zero-Remainder CE180 SOS + Exact Shrink Recurrence, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 512 (`γ = 10984/100`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim512.cert_w6_dim512

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
