import Submission.W6.W6TargetDim125
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim125.cfg125

def n : Nat := 125
def cycleBound : Nat := 1165290247507844134221458684684947458081591485200415733579987861759400
def spaceBound : Nat := 2377063647528
def gammaNumerator : Nat := 3912725
def gammaDenominator : Nat := 1000000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim125.cycleBound125 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim125.spaceBound125 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim125 in
  unfold spaceBound125 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum125 gammaDen125 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-9 v4 (`TOP158`) Virtual 5-Level `FP128` `Dm-2HKZ` Pure Primal BKZ (`beta = 126`, `44/88/101/125`, `T = 2` tours, `(65537/65536)^2` cushion, telescoped `HKZ_TAIL/DROP` + direct 4-Nat no-`pS` slack-collapsed `W9CutTree`, `112/112` `K=127/151` Kronecker-GMP CE certs `d = 49..160`) RV64IM prefix certificate through dim 125 (`gamma = 3912725/1000000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim125.cert_w6_dim125

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
