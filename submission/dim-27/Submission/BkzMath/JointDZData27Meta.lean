import Submission.BkzMath.JointDZData27Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData27
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem radialPQ_ok : checkLagPairBin radialCert.d radialCert.a radialP radialQ = true := by decide +kernel
theorem radialPLen_ok : decide (radialP.length ≤ 65530) = true := by decide +kernel
theorem radialMeta_ok : checkZubMetaI radialCert (radialP.headD 0) (radialQ.headD 0) 4320419128 1000000000 = true := by decide +kernel
theorem radialExtra_ok : checkExtraI radialCert = true := by decide +kernel

end HermiteSVP.Bkz.JointDZData27
