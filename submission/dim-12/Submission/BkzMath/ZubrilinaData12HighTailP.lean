import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem tailP : (polyShiftScaleI (polyScaleI (-1) radialP) 700 1 1).all (fun a => decide (0 ≤ a)) = true := by decide +kernel

end HermiteSVP.Bkz.ZubrilinaData12High
