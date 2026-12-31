import Submission.W6.W14Target
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.Target.cfgTarget

def n : Nat := 496
def cycleBound : Nat := 109855615386473529193264003742779032798355927213171080592861711607252360995469
def spaceBound : Nat := 2378185981416
def gammaNumerator : Nat := 828031
def gammaDenominator : Nat := 10000

private theorem cycleBound_eq : HermiteSVP.W6.Target.cycleBoundTarget = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.Target.spaceBoundTarget = spaceBound :=
  Nat.eq_of_beq_eq_true (by decide)

/-- Wave-16 5-Level `D+P` (`45/90/114/130 -> beta <= 172`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`, `130x80 -> 170x3 -> 171x4 -> 172x27 + 1-cone + d172`, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 496 (`gamma = 828031/10000 = 82.803100`, `W = 94.87%` of `2^256`, `S = 2378185981416` bits ≈ `276.86 GiB`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.Target.cert_w6_target

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
