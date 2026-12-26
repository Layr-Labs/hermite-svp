import Submission.W6.W6TargetDim896
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim896.cfg896

def n : Nat := 896
def cycleBound : Nat := 115770410580531525111222792597298474764957580637221562940616175351303578154500
def spaceBound : Nat := 2377269931816
def gammaNumerator : Nat := 3670
def gammaDenominator : Nat := 1

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim896.cycleBound896 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim896.spaceBound896 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim896 in
  unfold spaceBound896 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum896 gammaDen896 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-8 4-Level Dual-Precision FP128 Dm-2HKZ Pure Primal BKZ (`β = 164`, `b0=52/b1=96/b2=125`, `T = 90` tours, Exact Rational Bellman-Farkas DP + Zero-Remainder CE180 SOS + Exact Shrink Recurrence, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 896 (`γ = 3670/1`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim896.cert_w6_dim896

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
