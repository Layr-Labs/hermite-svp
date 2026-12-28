import Submission.BkzMath.JointCompactData32Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointCompactData32
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaJointCert
theorem radialMeta_ok : checkZubMetaI radialCert (radialP.headD 0) (radialQ.headD 0) 48861638055 10000000000 = true := by decide +kernel
theorem radialExtra_ok : checkExtraI radialCert = true := by decide +kernel

end HermiteSVP.Bkz.JointCompactData32
