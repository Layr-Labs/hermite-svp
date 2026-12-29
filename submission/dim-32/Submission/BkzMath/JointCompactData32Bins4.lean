import Submission.BkzMath.JointCompactData32Base
import Submission.BkzMath.PackedJointInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointCompactData32
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaJointCert
open HermiteSVP.Bkz.PackedJointInterval
theorem radialBin_ok_20 : checkZubBinI radialCert radialP 20 = true :=
  packedJointBinCheck_sound radialCert radialP 20 (by decide +kernel)
theorem radialBin_ok_21 : checkZubBinI radialCert radialP 21 = true :=
  packedJointBinCheck_sound radialCert radialP 21 (by decide +kernel)
theorem radialBin_ok_22 : checkZubBinI radialCert radialP 22 = true :=
  packedJointBinCheck_sound radialCert radialP 22 (by decide +kernel)
theorem radialBin_ok_23 : checkZubBinI radialCert radialP 23 = true :=
  packedJointBinCheck_sound radialCert radialP 23 (by decide +kernel)
theorem radialBin_ok_24 : checkZubBinI radialCert radialP 24 = true :=
  packedJointBinCheck_sound radialCert radialP 24 (by decide +kernel)

end HermiteSVP.Bkz.JointCompactData32
