import Submission.RiscvMainBase
import Submission.AepsDim33Wire

/-!
# Certified RV64IM DP-Tree AEPS Hermite-SVP Solver (`dim-33`, `γ = 459/100`)

Top-level challenge entry point re-exporting `HermiteSVP.RiscvChallenge.certificate`
from `Submission.RiscvMainBase` and `Submission.AepsDim33Wire`.
-/

namespace HermiteSVP.RiscvChallenge

/-- Official unconditional `dim-33` prefix certificate (`γ = 459/100`, `W = 2e20`, `S = 1,929,440`). -/
theorem certificate :
    RiscvPrefixCertificate n image cycleBound spaceBound gammaNumerator gammaDenominator :=
  HermiteSVP.AepsDim33Wire.certificate_dim33

end HermiteSVP.RiscvChallenge
