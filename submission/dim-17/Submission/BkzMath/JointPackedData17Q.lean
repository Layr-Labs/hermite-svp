import Submission.BkzMath.JointPackedData17Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointPackedData17
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaJointCert
theorem radialQ_eq : buildLaguerreComb 17 true radialCert.a = radialQ := by decide +kernel

end HermiteSVP.Bkz.JointPackedData17
