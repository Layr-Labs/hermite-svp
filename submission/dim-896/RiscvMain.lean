import Submission.W6.W6TargetDim896
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim896.cfg896

def n : Nat := 896
def cycleBound : Nat := 60028348928882481370586744659484548039639515383820862304186937114778266321850
def spaceBound : Nat := 2377268454056
def gammaNumerator : Nat := 442867
def gammaDenominator : Nat := 50

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim896.cycleBound896 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim896.spaceBound896 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim896 in
  unfold spaceBound896 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum896 gammaDen896 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-6 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 144`, `b0=44/b1=76/b2=109`, `T = 82` tours, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 896 (`γ = 442867/50`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim896.cert_w6_dim896

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
