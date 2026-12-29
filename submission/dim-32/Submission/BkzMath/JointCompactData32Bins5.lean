import Submission.BkzMath.JointCompactData32Base
import Submission.BkzMath.PackedJointInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointCompactData32
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaJointCert
open HermiteSVP.Bkz.PackedJointInterval
theorem radialBin_ok_25 : checkZubBinI radialCert radialP 25 = true :=
  packedJointBinCheck_sound radialCert radialP 25 (by decide +kernel)

end HermiteSVP.Bkz.JointCompactData32
