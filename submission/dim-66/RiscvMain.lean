import Submission.W6.W6TargetDim66
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim66.cfg66

def n : Nat := 66
def cycleBound : Nat := 610837629742015070358022697617109554644301988209895344215316217857750
def spaceBound : Nat := 2377062922536
def gammaNumerator : Nat := 2970102
def gammaDenominator : Nat := 1000000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim66.cycleBound66 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim66.spaceBound66 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim66 in
  unfold spaceBound66 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum66 gammaDen66 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-9 v4 (`TOP158`) Virtual 5-Level `FP128` `Dm-2HKZ` Pure Primal BKZ (`beta = 126`, `44/88/101/125`, `T = 2` tours, `(65537/65536)^2` cushion, telescoped `HKZ_TAIL/DROP` + direct 4-Nat no-`pS` slack-collapsed `W9CutTree`, `112/112` `K=127/151` Kronecker-GMP CE certs `d = 49..160`) RV64IM prefix certificate through dim 66 (`gamma = 2970102/1000000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim66.cert_w6_dim66

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
