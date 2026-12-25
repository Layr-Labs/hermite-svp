import Submission.W6.W6TargetDim176
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim176.cfg176

def n : Nat := 176
def cycleBound : Nat := 1161259047835533410887161830534481682562087104039840782919443958807627313900
def spaceBound : Nat := 2377064652200
def gammaNumerator : Nat := 6441
def gammaDenominator : Nat := 1000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim176.cycleBound176 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim176.spaceBound176 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim176 in
  unfold spaceBound176 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum176 gammaDen176 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-6.5 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 146`, `b0=44/b1=76/b2=109`, `T = 4` tours, K=95/119 CE SOS, `(4097/4096)^2` radius slack, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 176 (`γ = 6441/1000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim176.cert_w6_dim176

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
