import Submission.W6.W6TargetDim384
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 65536

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.TargetDim384.cfg384

def n : Nat := 384
def cycleBound : Nat := 114742062692357130963585355002436764611231706107735273451923613817145139546600
def spaceBound : Nat := 2377083072680
def gammaNumerator : Nat := 34878
def gammaDenominator : Nat := 1000

private theorem cycleBound_eq : HermiteSVP.W6.TargetDim384.cycleBound384 = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.TargetDim384.spaceBound384 = spaceBound := by
  open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
    HermiteSVP.W6.Layout HermiteSVP.W6.ExecBase HermiteSVP.W6.TargetDim384 in
  unfold spaceBound384 fixedSpaceBits w6TotalScratchBytes W6_EXTRA_BYTES
    gammaNum384 gammaDen384 spaceBound
  rw [HermiteSVP.W6.ExecBase.w6Image_byteSize]
  decide

/-- Wave-8 4-Level Dual-Precision FP128 Dm-2HKZ Pure Primal BKZ (`β = 165`, `b0=52/b1=96/b2=125`, `T = 68` tours, Exact Rational Bellman-Farkas DP + Zero-Remainder CE180 SOS + Exact Shrink Recurrence, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 384 (`γ = 34878/1000`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.TargetDim384.cert_w6_dim384

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
