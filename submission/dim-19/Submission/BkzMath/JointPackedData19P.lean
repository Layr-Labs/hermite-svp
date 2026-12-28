import Submission.BkzMath.JointPackedData19Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointPackedData19
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaJointCert
theorem radialP_eq : buildLaguerreComb 19 false radialCert.a = radialP := by decide +kernel

end HermiteSVP.Bkz.JointPackedData19
