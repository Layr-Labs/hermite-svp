import Submission.W6.W6TargetDim384
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim384.cfg384

def n : Nat := 384
def cycleBound : Nat := 91545644232188622437313735269413853833023602321138453967070186389499593745000
def spaceBound : Nat := 2377083072680
def gammaNumerator : Nat := 348763
def gammaDenominator : Nat := 10000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim384.cycleBound384 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim384.spaceBound384 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim384 in
  unfold spaceBound384 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum384 gammaDen384 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-12A 4-Level Dual-Precision `FP128` `Dm-2HKZ` Pure Primal BKZ (`beta = 165`, `52/96/125`, `T = 200` tours, `2^44` precision tier preserving `EPS_TOP_W8 = 16500` + Single-`h2` DW5 Bellman-Farkas DP + Zero-Remainder CE180 SOS, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 384 (`gamma = 348763/10000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim384.cert_w6_dim384

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
