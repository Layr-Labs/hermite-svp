import Submission.BkzMath.ZubrilinaData32HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData32High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem radialP_eq : buildLaguerreComb 32 false radialCert.a = radialP := by decide +kernel

end HermiteSVP.Bkz.ZubrilinaData32High
