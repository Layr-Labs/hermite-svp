import Submission.W6.W14Target
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.Target.cfgTarget

def n : Nat := 639
def cycleBound : Nat := 115713905495914256441150723824760217801304212211021358031170064882886432775418
def spaceBound : Nat := 2378217214376
def gammaNumerator : Nat := 2888569
def gammaDenominator : Nat := 10000

private theorem cycleBound_eq : HermiteSVP.W6.Target.cycleBoundTarget = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.Target.spaceBoundTarget = spaceBound :=
  Nat.eq_of_beq_eq_true (by decide)

/-- Wave-16 5-Level `D+P` (`45/90/114/130 -> beta <= 172`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`, `130x120 -> 169x3 -> 170x5 -> 171x3 -> 172x17 + 2-cone + d172`, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 639 (`gamma = 2888569/10000 = 288.856900`, `W = 99.93%` of `2^256`, `S = 2378217214376` bits ≈ `276.86 GiB`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.Target.cert_w6_target

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
