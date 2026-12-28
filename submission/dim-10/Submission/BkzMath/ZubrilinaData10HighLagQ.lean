import Submission.BkzMath.ZubrilinaData10HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData10High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem radialQ_eq : buildLaguerreComb 10 true radialCert.a = radialQ := by
  rw [← laguerreFast_eq 10 (by decide) true radialCert.a]
  decide +kernel

end HermiteSVP.Bkz.ZubrilinaData10High
