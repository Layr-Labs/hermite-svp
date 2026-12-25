import Submission.W6.W6TargetDim704
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim704.cfg704

def n : Nat := 704
def cycleBound : Nat := 30128708041648190778828721812976424711313606227288835321193900021788849671875
def spaceBound : Nat := 2377189704360
def gammaNumerator : Nat := 1273
def gammaDenominator : Nat := 1

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim704.cycleBound704 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim704.spaceBound704 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim704 in
  unfold spaceBound704 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum704 gammaDen704 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-6 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 144`, `b0=44/b1=76/b2=109`, `T = 55` tours, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 704 (`γ = 1273/1`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim704.cert_w6_dim704

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
