import Submission.W6.W6TargetDim300
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim300.cfg300

def n : Nat := 300
def cycleBound : Nat := 1801046772539981589582601144322359303079205189463377561106036264803064644900
def spaceBound : Nat := 2377074209064
def gammaNumerator : Nat := 18430
def gammaDenominator : Nat := 1000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim300.cycleBound300 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim300.spaceBound300 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim300 in
  unfold spaceBound300 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum300 gammaDen300 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-7 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 155`, `b0=52/b1=96/b2=125`, `T = 11` tours, Lovász-HKZ-Tail/Drop + `S_(s/2)`-Cut + Shared-Box DW5, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 300 (`γ = 18430/1000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim300.cert_w6_dim300

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
