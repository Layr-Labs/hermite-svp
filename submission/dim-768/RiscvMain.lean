import Submission.W6.W6TargetDim768
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim768.cfg768

def n : Nat := 768
def cycleBound : Nat := 115080081824131783494058706565669955264039058601679751901960060215346476582200
def spaceBound : Nat := 2377215315752
def gammaNumerator : Nat := 1145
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

/-- Wave-8 4-Level Dual-Precision FP128 Dm-2HKZ Pure Primal BKZ (`β = 164`, `b0=52/b1=96/b2=125`, `T = 108` tours, Exact Rational Bellman-Farkas DP + Zero-Remainder CE180 SOS + Exact Shrink Recurrence, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 768 (`γ = 1145/1`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim768.cert_w6_dim768

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
