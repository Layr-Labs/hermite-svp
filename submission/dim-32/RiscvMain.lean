import Submission.RiscvMainBase
import Submission.AepsDim33Wire

/-!
# Certified RV64IM DP-Tree AEPS Hermite-SVP Solver (`dim-32`, `γ = 334/100`)

Top-level challenge entry point re-exporting `HermiteSVP.RiscvChallenge.certificate`
from `Submission.RiscvMainBase` and `Submission.AepsDim33Wire`.
-/

namespace HermiteSVP.RiscvChallenge

/-- Official unconditional `dim-32` prefix certificate (`γ = 334/100`, `W = 9e20`, `S = 1,909,536`). -/
theorem certificate :
    RiscvPrefixCertificate n image cycleBound spaceBound gammaNumerator gammaDenominator :=
  HermiteSVP.AepsDim33Wire.certificate_dim33

end HermiteSVP.RiscvChallenge
