import Submission.BkzMath.JointDZData48PackedBase
import Submission.BkzMath.PackedJointInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointDZData48
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert
open HermiteSVP.Bkz.PackedJointInterval
theorem radialBin_ok_12 : checkZubBinI radialCert radialP 12 = true :=
  packedJointBinCheck_sound radialCert radialP 12 (by decide)
theorem radialBin_ok_13 : checkZubBinI radialCert radialP 13 = true :=
  packedJointBinCheck_sound radialCert radialP 13 (by decide)
theorem radialBin_ok_14 : checkZubBinI radialCert radialP 14 = true :=
  packedJointBinCheck_sound radialCert radialP 14 (by decide)
theorem radialBin_ok_15 : checkZubBinI radialCert radialP 15 = true :=
  packedJointBinCheck_sound radialCert radialP 15 (by decide)

end HermiteSVP.Bkz.JointDZData48
