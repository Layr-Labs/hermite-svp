import Submission.W6.W6TargetDim988
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim988.cfg988

def n : Nat := 988
def cycleBound : Nat := 115392586157247166767206334397080933089077071756823693997855040770314483608750
def spaceBound : Nat := 2377376806824
def gammaNumerator : Nat := 82059689
def gammaDenominator : Nat := 10000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim988.cycleBound988 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim988.spaceBound988 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim988 in
  unfold spaceBound988 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum988 gammaDen988 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-12A 4-Level Dual-Precision `FP128` `Dm-2HKZ` Pure Primal BKZ (`beta = 165`, `52/96/125`, `T = 70` tours, `2^44` precision tier preserving `EPS_TOP_W8 = 16500` + Single-`h2` DW5 Bellman-Farkas DP + Zero-Remainder CE180 SOS, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 988 (`gamma = 82059689/10000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim988.cert_w6_dim988

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
