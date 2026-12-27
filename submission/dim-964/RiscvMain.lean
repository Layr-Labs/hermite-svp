import Submission.W6.W6TargetDim964
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim964.cfg964

def n : Nat := 964
def cycleBound : Nat := 115282904530706465540412106705606463211874909915987086052736768006071480364200
def spaceBound : Nat := 2377361807784
def gammaNumerator : Nat := 65826468
def gammaDenominator : Nat := 10000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim964.cycleBound964 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim964.spaceBound964 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim964 in
  unfold spaceBound964 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum964 gammaDen964 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-12A 4-Level Dual-Precision `FP128` `Dm-2HKZ` Pure Primal BKZ (`beta = 165`, `52/96/125`, `T = 72` tours, `2^44` precision tier preserving `EPS_TOP_W8 = 16500` + Single-`h2` DW5 Bellman-Farkas DP + Zero-Remainder CE180 SOS, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 964 (`gamma = 65826468/10000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim964.cert_w6_dim964

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
