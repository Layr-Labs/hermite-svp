import Submission.W6.W6TargetDim210
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 1048576
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim210.cfg210

def n : Nat := 210
def cycleBound : Nat := 26252974028397484965191794444893197783614055586429214810062672951598517735000
def spaceBound : Nat := 2377068323496
def gammaNumerator : Nat := 8145328
def gammaDenominator : Nat := 1000000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim210.cycleBound210 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim210.spaceBound210 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim210 in
  unfold spaceBound210 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum210 gammaDen210 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-9 v4 (`TOP158`) Virtual 5-Level `FP128` `Dm-2HKZ` Pure Primal BKZ (`beta = 158`, `44/88/101/125`, `T = 200` tours, `(65537/65536)^2` cushion, telescoped `HKZ_TAIL/DROP` + direct 4-Nat no-`pS` slack-collapsed `W9CutTree`, `112/112` `K=127/151` Kronecker-GMP CE certs `d = 49..160`) RV64IM prefix certificate through dim 210 (`gamma = 8145328/1000000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim210.cert_w6_dim210

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
