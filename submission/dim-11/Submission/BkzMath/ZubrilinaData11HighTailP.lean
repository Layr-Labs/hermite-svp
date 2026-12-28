import Submission.BkzMath.ZubrilinaData11HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData11High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem tailP : packedSignCheck ((polyScaleI (-1) radialP)).reverse 0 1 700 = true := by decide +kernel

end HermiteSVP.Bkz.ZubrilinaData11High
