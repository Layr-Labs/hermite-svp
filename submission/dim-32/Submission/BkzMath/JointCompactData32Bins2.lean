import Submission.BkzMath.JointCompactData32Base
import Submission.BkzMath.PackedJointInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointCompactData32
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaJointCert
open HermiteSVP.Bkz.PackedJointInterval
theorem radialBin_ok_10 : checkZubBinI radialCert radialP 10 = true :=
  packedJointBinCheck_sound radialCert radialP 10 (by decide +kernel)
theorem radialBin_ok_11 : checkZubBinI radialCert radialP 11 = true :=
  packedJointBinCheck_sound radialCert radialP 11 (by decide +kernel)
theorem radialBin_ok_12 : checkZubBinI radialCert radialP 12 = true :=
  packedJointBinCheck_sound radialCert radialP 12 (by decide +kernel)
theorem radialBin_ok_13 : checkZubBinI radialCert radialP 13 = true :=
  packedJointBinCheck_sound radialCert radialP 13 (by decide +kernel)
theorem radialBin_ok_14 : checkZubBinI radialCert radialP 14 = true :=
  packedJointBinCheck_sound radialCert radialP 14 (by decide +kernel)

end HermiteSVP.Bkz.JointCompactData32
