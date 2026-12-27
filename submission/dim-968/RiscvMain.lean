import Submission.W6.W6TargetDim968
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim968.cfg968

def n : Nat := 968
def cycleBound : Nat := 114241636178039126494484114850271109152329811581876382676175385362722352091875
def spaceBound : Nat := 2377364282024
def gammaNumerator : Nat := 68298207
def gammaDenominator : Nat := 10000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim968.cycleBound968 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim968.spaceBound968 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim968 in
  unfold spaceBound968 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum968 gammaDen968 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-12A 4-Level Dual-Precision `FP128` `Dm-2HKZ` Pure Primal BKZ (`beta = 165`, `52/96/125`, `T = 71` tours, `2^44` precision tier preserving `EPS_TOP_W8 = 16500` + Single-`h2` DW5 Bellman-Farkas DP + Zero-Remainder CE180 SOS, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 968 (`gamma = 68298207/10000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim968.cert_w6_dim968

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
