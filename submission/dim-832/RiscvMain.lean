import Submission.W6.W6TargetDim832
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim832.cfg832

def n : Nat := 832
def cycleBound : Nat := 56333221366869687061995103954280771418905930658838896185001543406550833507300
def spaceBound : Nat := 2377240068776
def gammaNumerator : Nat := 4633
def gammaDenominator : Nat := 1

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim832.cycleBound832 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim832.spaceBound832 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim832 in
  unfold spaceBound832 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum832 gammaDen832 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-6 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 144`, `b0=44/b1=76/b2=109`, `T = 84` tours, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 832 (`γ = 4633/1`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim832.cert_w6_dim832

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
