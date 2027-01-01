import Submission.BkzMath.ZubrilinaData10HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData10High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem radialP_eq : buildLaguerreComb 10 false radialCert.a = radialP := by
  rw [← laguerreFast_eq 10 (by decide) false radialCert.a]
  decide +kernel

end HermiteSVP.Bkz.ZubrilinaData10High
