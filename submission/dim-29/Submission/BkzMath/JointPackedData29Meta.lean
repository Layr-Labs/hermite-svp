import Submission.BkzMath.JointPackedData29Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointPackedData29
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaJointCert
theorem radialMeta_ok : checkZubMetaI radialCert (radialP.headD 0) (radialQ.headD 0) 45408985393 10000000000 = true := by decide +kernel
theorem radialExtra_ok : checkExtraI radialCert = true := by decide +kernel

end HermiteSVP.Bkz.JointPackedData29
