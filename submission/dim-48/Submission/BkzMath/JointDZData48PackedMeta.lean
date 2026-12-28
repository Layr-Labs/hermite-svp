import Submission.BkzMath.JointDZData48PackedBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointDZData48
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert
theorem radialMeta_ok : checkZubMetaI radialCert (radialP.headD 0) (radialQ.headD 0) 676712 100000 = true := by decide
theorem radialExtra_ok : checkExtraI radialCert = true := by decide

end HermiteSVP.Bkz.JointDZData48
