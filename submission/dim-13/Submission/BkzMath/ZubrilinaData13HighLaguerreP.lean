import Submission.BkzMath.ZubrilinaData13HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData13High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem radialP_eq : buildLaguerreComb 13 false radialCert.a = radialP := by decide +kernel

end HermiteSVP.Bkz.ZubrilinaData13High
