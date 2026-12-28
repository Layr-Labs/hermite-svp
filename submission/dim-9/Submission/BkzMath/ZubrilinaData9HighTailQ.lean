import Submission.BkzMath.ZubrilinaData9HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData9High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem tailQ : packedSignCheck (radialQ).reverse 0 1 700 = true := by decide +kernel

end HermiteSVP.Bkz.ZubrilinaData9High
