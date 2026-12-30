import Submission.W6.W6TargetDim1023
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim1023.cfg1023

def n : Nat := 1023
def cycleBound : Nat := 114038912616165069548097369312378132146984074392007323073260901482195507944000
def spaceBound : Nat := 2377399342568
def gammaNumerator : Nat := 98507409
def gammaDenominator : Nat := 10000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim1023.cycleBound1023 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim1023.spaceBound1023 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim1023 in
  unfold spaceBound1023 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum1023 gammaDen1023 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-14 5-Level Dual-Precision `FP128` `Dm-2HKZ` Pure Primal BKZ (`beta = 168`, `45/90/114/130`, `T = 65` tours, `22 * 2^40` precision tier + Exact 20-Segment 1D Inner `L2/L3` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` TOP + Zero-Remainder CE180 SOS, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 1023 (`gamma = 98507409/10000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim1023.cert_w6_dim1023

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
