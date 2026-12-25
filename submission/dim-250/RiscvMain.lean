import Submission.W6.W6TargetDim250
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim250.cfg250

def n : Nat := 250
def cycleBound : Nat := 7773759720890140007957480752389518138189555546668327016154479383202837611800
def spaceBound : Nat := 2377070679208
def gammaNumerator : Nat := 1588
def gammaDenominator : Nat := 125

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim250.cycleBound250 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim250.spaceBound250 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim250 in
  unfold spaceBound250 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum250 gammaDen250 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-6.5 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 146`, `b0=44/b1=76/b2=109`, `T = 8` tours, K=95/119 CE SOS, `(4097/4096)^2` radius slack, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 250 (`γ = 1588/125`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim250.cert_w6_dim250

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
