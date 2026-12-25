import Submission.W6.W6TargetDim256
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim256.cfg256

def n : Nat := 256
def cycleBound : Nat := 936895427327694668106536074733673520113760161764396726712079805738947168800
def spaceBound : Nat := 2377071072040
def gammaNumerator : Nat := 12369
def gammaDenominator : Nat := 1000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim256.cycleBound256 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim256.spaceBound256 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim256 in
  unfold spaceBound256 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum256 gammaDen256 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-7 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 155`, `b0=52/b1=96/b2=125`, `T = 8` tours, Lovász-HKZ-Tail/Drop + `S_(s/2)`-Cut + Shared-Box DW5, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 256 (`γ = 12369/1000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim256.cert_w6_dim256

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
