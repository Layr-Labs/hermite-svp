import Submission.BkzMath.ZubrilinaData11HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData11High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem radialP_eq : buildLaguerreComb 11 false radialCert.a = radialP := by decide +kernel

end HermiteSVP.Bkz.ZubrilinaData11High
