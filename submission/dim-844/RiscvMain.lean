import Submission.W6.W6TargetDim844
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim844.cfg844

def n : Nat := 844
def cycleBound : Nat := 115691243620395799558179354579216126197176386901716841102964972030089796252525
def spaceBound : Nat := 2377246700008
def gammaNumerator : Nat := 19653901
def gammaDenominator : Nat := 10000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim844.cycleBound844 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim844.spaceBound844 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim844 in
  unfold spaceBound844 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum844 gammaDen844 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-14 5-Level Dual-Precision `FP128` `Dm-2HKZ` Pure Primal BKZ (`beta = 168`, `45/90/114/130`, `T = 83` tours, `22 * 2^40` precision tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP + Zero-Remainder CE180 SOS, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 844 (`gamma = 19653901/10000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim844.cert_w6_dim844

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
