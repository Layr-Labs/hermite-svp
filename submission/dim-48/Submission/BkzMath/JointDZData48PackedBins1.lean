import Submission.BkzMath.JointDZData48PackedBase
import Submission.BkzMath.PackedJointInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointDZData48
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert
open HermiteSVP.Bkz.PackedJointInterval
theorem radialBin_ok_4 : checkZubBinI radialCert radialP 4 = true :=
  packedJointBinCheck_sound radialCert radialP 4 (by decide)
theorem radialBin_ok_5 : checkZubBinI radialCert radialP 5 = true :=
  packedJointBinCheck_sound radialCert radialP 5 (by decide)
theorem radialBin_ok_6 : checkZubBinI radialCert radialP 6 = true :=
  packedJointBinCheck_sound radialCert radialP 6 (by decide)
theorem radialBin_ok_7 : checkZubBinI radialCert radialP 7 = true :=
  packedJointBinCheck_sound radialCert radialP 7 (by decide)

end HermiteSVP.Bkz.JointDZData48
