import Submission.BkzMath.JointDZData23Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 64000000

namespace HermiteSVP.Bkz.JointDZData23
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem pq_ok : checkLagPairBin cert.d cert.a radialP radialQ = true := by decide +kernel
theorem plen_ok : decide (radialP.length ≤ 65530) = true := by decide +kernel
theorem meta_ok : checkZubMetaI cert (radialP.headD 0) (radialQ.headD 0) 3872982144 1000000000 = true := by decide +kernel
theorem extra_ok : checkExtraI cert = true := by decide +kernel

end HermiteSVP.Bkz.JointDZData23
