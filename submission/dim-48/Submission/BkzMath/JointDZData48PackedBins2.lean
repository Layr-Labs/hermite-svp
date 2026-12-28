import Submission.BkzMath.JointDZData48PackedBase
import Submission.BkzMath.PackedJointInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointDZData48
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert
open HermiteSVP.Bkz.PackedJointInterval
theorem radialBin_ok_8 : checkZubBinI radialCert radialP 8 = true :=
  packedJointBinCheck_sound radialCert radialP 8 (by decide)
theorem radialBin_ok_9 : checkZubBinI radialCert radialP 9 = true :=
  packedJointBinCheck_sound radialCert radialP 9 (by decide)
theorem radialBin_ok_10 : checkZubBinI radialCert radialP 10 = true :=
  packedJointBinCheck_sound radialCert radialP 10 (by decide)
theorem radialBin_ok_11 : checkZubBinI radialCert radialP 11 = true :=
  packedJointBinCheck_sound radialCert radialP 11 (by decide)

end HermiteSVP.Bkz.JointDZData48
