import Submission.W6.W6TargetDim1000
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim1000.cfg1000

def n : Nat := 1000
def cycleBound : Nat := 114986679020224593892165523738581960567029302584039615934544006889870697564300
def spaceBound : Nat := 2377382970664
def gammaNumerator : Nat := 14041
def gammaDenominator : Nat := 1

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim1000.cycleBound1000 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim1000.spaceBound1000 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim1000 in
  unfold spaceBound1000 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum1000 gammaDen1000 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-7 4-Level FP128 Dm-2HKZ Pure Primal BKZ (`β = 155`, `b0=52/b1=96/b2=125`, `T = 127` tours, Lovász-HKZ-Tail/Drop + `S_(s/2)`-Cut + Shared-Box DW5, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 1000 (`γ = 14041/1`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim1000.cert_w6_dim1000

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
