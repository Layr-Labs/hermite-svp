import Submission.W6.W6TargetDim970
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim970.cfg970

def n : Nat := 970
def cycleBound : Nat := 115339446906714372965065781460933690986803750103313499539682102015511700625825
def spaceBound : Nat := 2377365523752
def gammaNumerator : Nat := 64716841
def gammaDenominator : Nat := 10000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim970.cycleBound970 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim970.spaceBound970 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim970 in
  unfold spaceBound970 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum970 gammaDen970 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-13 PLZ 4-Level Dual-Precision `FP128` `Dm-2HKZ` Pure Primal BKZ (`beta = 167`, `52/96/125`, `T = 69` tours, `2^44` precision tier preserving `EPS_TOP_W8 = 16500` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` + `(lov16+1)`-aligned `Z`-lattice + Single-`h2` DW5 + Zero-Remainder CE180 SOS, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 970 (`gamma = 64716841/10000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim970.cert_w6_dim970

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
