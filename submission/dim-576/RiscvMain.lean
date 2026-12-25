import Submission.W6.W6TargetDim576
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim576.cfg576

def n : Nat := 576
def cycleBound : Nat := 115512012669064895546222296236430069508556839478836588043452369081885698725725
def spaceBound : Nat := 2377126458408
def gammaNumerator : Nat := 34093
def gammaDenominator : Nat := 100

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim576.cycleBound576 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim576.spaceBound576 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim576 in
  unfold spaceBound576 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum576 gammaDen576 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-6 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 145`, `b0=44/b1=76/b2=109`, `T = 41` tours, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 576 (`γ = 34093/100`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim576.cert_w6_dim576

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
