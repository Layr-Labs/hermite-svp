import Submission.BkzMath.JointDZData48PackedBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointDZData48
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert
theorem radialPQ_ok : checkLagPairBin radialCert.d radialCert.a radialP radialQ = true := by decide
theorem radialPlen_ok : decide (radialP.length ≤ 65530) = true := by decide

end HermiteSVP.Bkz.JointDZData48
