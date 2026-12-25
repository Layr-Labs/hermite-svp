import Submission.W6.W6TargetDim1000
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim1000.cfg1000

def n : Nat := 1000
def cycleBound : Nat := 79026665680880390158875625954311970798674985302120083628784491523539833059875
def spaceBound : Nat := 2377382966440
def gammaNumerator : Nat := 25397
def gammaDenominator : Nat := 1

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim1000.cycleBound1000 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim1000.spaceBound1000 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim1000 in
  unfold spaceBound1000 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum1000 gammaDen1000 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-6 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 144`, `b0=44/b1=76/b2=109`, `T = 95` tours, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 1000 (`γ = 25397/1`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim1000.cert_w6_dim1000

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
