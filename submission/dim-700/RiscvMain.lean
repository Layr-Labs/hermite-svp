import Submission.W6.W6TargetDim700
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim700.cfg700

def n : Nat := 700
def cycleBound : Nat := 32315032042899972535918189429046260739158979124922890618117750956379518124500
def spaceBound : Nat := 2377156909864
def gammaNumerator : Nat := 8106
def gammaDenominator : Nat := 10

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim700.cycleBound700 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim700.spaceBound700 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim700 in
  unfold spaceBound700 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum700 gammaDen700 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-7 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 155`, `b0=52/b1=96/b2=125`, `T = 55` tours, Lovász-HKZ-Tail/Drop + `S_(s/2)`-Cut + Shared-Box DW5, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 700 (`γ = 8106/10`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim700.cert_w6_dim700

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
