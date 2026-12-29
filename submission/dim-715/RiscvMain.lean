import Submission.W6.W6TargetDim715
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim715.cfg715

def n : Nat := 715
def cycleBound : Nat := 115669541018947338747685637783509422575331704494009001273750612581479957727000
def spaceBound : Nat := 2377195182568
def gammaNumerator : Nat := 6219018
def gammaDenominator : Nat := 10000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim715.cycleBound715 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim715.spaceBound715 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim715 in
  unfold spaceBound715 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum715 gammaDen715 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-14 5-Level Dual-Precision `FP128` `Dm-2HKZ` Pure Primal BKZ (`beta = 168`, `45/90/114/130`, `T = 102` tours, `22 * 2^40` precision tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP + Zero-Remainder CE180 SOS, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 715 (`gamma = 6219018/10000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim715.cert_w6_dim715

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
