import Submission.BkzMath.ZubrilinaData9HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData9High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem radialP_eq : buildLaguerreComb 9 false radialCert.a = radialP := by decide +kernel

end HermiteSVP.Bkz.ZubrilinaData9High
