import Submission.BkzMath.ZubrilinaData15HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData15High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem radialWP_ok : checkSosI (polyScaleI (-1) (polyShiftScaleI radialP
    (radialCert.tau0Num * radialCert.eNums.getD radialCert.gamNums.length 0)
    (radialCert.tau0Den * radialCert.eDen) radialCert.scP)) radialCert.wP = true := by decide +kernel

end HermiteSVP.Bkz.ZubrilinaData15High
