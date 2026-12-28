import Submission.W6.W6TargetDim920
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim920.cfg920

def n : Nat := 920
def cycleBound : Nat := 114563381940244421223904235876395621693625362797702984874249234609241382311525
def spaceBound : Nat := 2377281098152
def gammaNumerator : Nat := 41165229
def gammaDenominator : Nat := 10000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim920.cycleBound920 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim920.spaceBound920 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim920 in
  unfold spaceBound920 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum920 gammaDen920 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-13 PLZ 4-Level Dual-Precision `FP128` `Dm-2HKZ` Pure Primal BKZ (`beta = 167`, `52/96/125`, `T = 73` tours, `2^44` precision tier preserving `EPS_TOP_W8 = 16500` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` + `(lov16+1)`-aligned `Z`-lattice + Single-`h2` DW5 + Zero-Remainder CE180 SOS, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 920 (`gamma = 41165229/10000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim920.cert_w6_dim920

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
