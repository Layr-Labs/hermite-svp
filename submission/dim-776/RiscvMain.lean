import Submission.W6.W6TargetDim776
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim776.cfg776

def n : Nat := 776
def cycleBound : Nat := 115634102550803133112797318698839967691732120447991662907824713565672106226900
def spaceBound : Nat := 2377218481640
def gammaNumerator : Nat := 10714119
def gammaDenominator : Nat := 10000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim776.cycleBound776 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim776.spaceBound776 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim776 in
  unfold spaceBound776 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum776 gammaDen776 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-14 5-Level Dual-Precision `FP128` `Dm-2HKZ` Pure Primal BKZ (`beta = 168`, `45/90/114/130`, `T = 92` tours, `22 * 2^40` precision tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP + Zero-Remainder CE180 SOS, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 776 (`gamma = 10714119/10000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim776.cert_w6_dim776

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
