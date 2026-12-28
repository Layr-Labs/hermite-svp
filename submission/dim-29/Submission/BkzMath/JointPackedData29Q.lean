import Submission.BkzMath.JointPackedData29Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointPackedData29
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaJointCert
theorem radialQ_eq : buildLaguerreComb 29 true radialCert.a = radialQ := by decide +kernel

end HermiteSVP.Bkz.JointPackedData29
