import Submission.W6.W14Target
import RiscvArtifact

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image :=
  HermiteSVP.W6.Program.w6Image HermiteSVP.W6.Target.cfgTarget

def n : Nat := 570
def cycleBound : Nat := 115581557714049329670406811688245786304828917230836499882923854381753537123720
def spaceBound : Nat := 2378201143400
def gammaNumerator : Nat := 1579603
def gammaDenominator : Nat := 10000

private theorem cycleBound_eq : HermiteSVP.W6.Target.cycleBoundTarget = cycleBound :=
  Nat.eq_of_beq_eq_true (by decide)

private theorem spaceBound_eq : HermiteSVP.W6.Target.spaceBoundTarget = spaceBound :=
  Nat.eq_of_beq_eq_true (by decide)

/-- Wave-16 5-Level `D+P` (`45/90/114/130 -> beta <= 172`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`, `130x100 -> 169x2 -> 170x5 -> 171x3 -> 172x21 + 2-cone + d172`, 100% deterministic `Pr = 1`) RV64IM prefix certificate through dim 570 (`gamma = 1579603/10000 = 157.960300`, `W = 99.82%` of `2^256`, `S = 2378201143400` bits ≈ `276.86 GiB`). -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [← cycleBound_eq, ← spaceBound_eq]
  exact HermiteSVP.W6.Target.cert_w6_target

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate
#print axioms image_matches_artifact

end HermiteSVP.RiscvChallenge
