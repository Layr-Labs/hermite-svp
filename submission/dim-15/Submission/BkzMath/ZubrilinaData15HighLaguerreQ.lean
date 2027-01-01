import Submission.BkzMath.ZubrilinaData15HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData15High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem radialQ_eq : buildLaguerreComb 15 true radialCert.a = radialQ := by decide +kernel

end HermiteSVP.Bkz.ZubrilinaData15High
