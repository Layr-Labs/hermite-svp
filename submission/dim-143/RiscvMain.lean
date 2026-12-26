import Submission.W6.W6TargetDim143
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim143.cfg143

def n : Nat := 143
def cycleBound : Nat := 10928579705658708855576132747718310614137469321326019002782474865670270050
def spaceBound : Nat := 2377063973096
def gammaNumerator : Nat := 4165370
def gammaDenominator : Nat := 1000000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim143.cycleBound143 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim143.spaceBound143 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim143 in
  unfold spaceBound143 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum143 gammaDen143 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-9 v4 (`TOP158`) Virtual 5-Level `FP128` `Dm-2HKZ` Pure Primal BKZ (`beta = 143`, `44/88/101/125`, `T = 2` tours, `(65537/65536)^2` cushion, telescoped `HKZ_TAIL/DROP` + direct 4-Nat no-`pS` slack-collapsed `W9CutTree`, `112/112` `K=127/151` Kronecker-GMP CE certs `d = 49..160`) RV64IM prefix certificate through dim 143 (`gamma = 4165370/1000000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim143.cert_w6_dim143

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
