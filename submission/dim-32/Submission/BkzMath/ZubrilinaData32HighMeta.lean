import Submission.BkzMath.ZubrilinaData32HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData32High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem radialMeta_ok : checkZubMetaI radialCert (radialP.headD 0) (radialQ.headD 0) 4886204075 1000000000 = true := by decide +kernel

end HermiteSVP.Bkz.ZubrilinaData32High
