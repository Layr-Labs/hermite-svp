import Submission.W6.W6TargetDim949
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim949.cfg949

def n : Nat := 949
def cycleBound : Nat := 115634276024768406068509772867882729622283085034863083407539744748896809040275
def spaceBound : Nat := 2377294982888
def gammaNumerator : Nat := 53486698
def gammaDenominator : Nat := 10000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim949.cycleBound949 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim949.spaceBound949 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim949 in
  unfold spaceBound949 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum949 gammaDen949 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-13 PLZ 4-Level Dual-Precision `FP128` `Dm-2HKZ` Pure Primal BKZ (`beta = 167`, `52/96/125`, `T = 71` tours, `2^44` precision tier preserving `EPS_TOP_W8 = 16500` + Piecewise-Linear-in-`(P, z)` `W13PLZBellman` + `(lov16+1)`-aligned `Z`-lattice + Single-`h2` DW5 + Zero-Remainder CE180 SOS, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 949 (`gamma = 53486698/10000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim949.cert_w6_dim949

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
