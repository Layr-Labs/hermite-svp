import Submission.W6.W6TargetDim600
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim600.cfg600

def n : Nat := 600
def cycleBound : Nat := 112985785423501170985966467120446933544503306016447229855489479380959345367150
def spaceBound : Nat := 2377131882024
def gammaNumerator : Nat := 43387
def gammaDenominator : Nat := 100

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim600.cycleBound600 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim600.spaceBound600 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim600 in
  unfold spaceBound600 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum600 gammaDen600 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-6 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 145`, `b0=44/b1=76/b2=109`, `T = 38` tours, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 600 (`γ = 43387/100`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim600.cert_w6_dim600

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
