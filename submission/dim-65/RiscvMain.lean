import Challenge
import RiscvArtifact
import Submission.Tower.FullProgram

/-!
# Certified RV64IM Randomized Superlattice + 1-FIFO Tower Solver (`dim-65`, `n ≤ 65`)

Exports the scored `HermiteSVP.RiscvChallenge` contract matching `submission/dim-65/claim.json`
and `submission/dim-65/programs.json` verbatim:
- `n = 65`
- `cycleBound = 497289251314169983639427077799` (`W_CLAIM`)
- `spaceBound = 142962266571249025024` (`S_CLAIM = 2^67 - 2^62`)
- `gammaNumerator / gammaDenominator = 2951135 / 1000000` (`γ_65 = 2.951135`)
- `image = RiscvArtifact.image` (`5,802` RV64IM instructions + `12,320` B `.rodata` = `35,528` B)
- `certificate : RiscvPrefixCertificate n image cycleBound spaceBound gammaNumerator gammaDenominator`
- `image_matches_artifact : image = RiscvArtifact.image`

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `unsafe`, zero `partial`,
zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 65

def cycleBound : Nat := 497289251314169983639427077799

def spaceBound : Nat := 142962266571249025024

def gammaNumerator : Nat := 2951135

def gammaDenominator : Nat := 1000000

private theorem image_eq_fullImage : image = Submission.Tower.fullImage := rfl

theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  rw [image_eq_fullImage,
      show spaceBound = Submission.Tower.S_CLAIM by unfold spaceBound Submission.Tower.S_CLAIM; decide]
  exact Submission.Tower.fullProgram_certificate

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
