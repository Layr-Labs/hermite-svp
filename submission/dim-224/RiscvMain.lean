import Submission.W6.W6TargetDim224
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim224.cfg224

def n : Nat := 224
def cycleBound : Nat := 26217573088507601299462230214100514047454201420055030123693627231961120606050
def spaceBound : Nat := 2377069098408
def gammaNumerator : Nat := 10383
def gammaDenominator : Nat := 1000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim224.cycleBound224 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim224.spaceBound224 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim224 in
  unfold spaceBound224 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum224 gammaDen224 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-6 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 146`, `b0=44/b1=76/b2=109`, `T = 6` tours, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 224 (`γ = 10383/1000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim224.cert_w6_dim224

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
