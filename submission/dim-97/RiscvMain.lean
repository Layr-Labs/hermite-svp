import Submission.W6.W6TargetDim97
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim97.cfg97

def n : Nat := 97
def cycleBound : Nat := 902160191618976103913387368788346419162199859509999277610313183297600
def spaceBound : Nat := 2377063247912
def gammaNumerator : Nat := 3499598
def gammaDenominator : Nat := 1000000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim97.cycleBound97 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim97.spaceBound97 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim97 in
  unfold spaceBound97 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum97 gammaDen97 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-9 v4 (`TOP158`) Virtual 5-Level `FP128` `Dm-2HKZ` Pure Primal BKZ (`beta = 126`, `44/88/101/125`, `T = 2` tours, `(65537/65536)^2` cushion, telescoped `HKZ_TAIL/DROP` + direct 4-Nat no-`pS` slack-collapsed `W9CutTree`, `112/112` `K=127/151` Kronecker-GMP CE certs `d = 49..160`) RV64IM prefix certificate through dim 97 (`gamma = 3499598/1000000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim97.cert_w6_dim97

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
