import DeterministicCertificate
import OutputCapacity
import RiscvArtifact
import Submission.BaseCert

/-! Certified RV64IM Hermite-SVP prefix certificate for `dim-512` (`n ≤ 512`):
the exact-cycle-tightened Fixed-Point Dual-BKZ-16 solver (grittygrease dim-512 tree).
-/

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 512

def cycleBound : Nat := 21669755089861534054783070015

def spaceBound : Nat := 425460000

def gammaNumerator : Nat := 250839020

def gammaDenominator : Nat := 1

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator :=
  HermiteSVP.BaseCert.certificate

theorem image_matches_artifact : image = RiscvArtifact.image := rfl

end HermiteSVP.RiscvChallenge
