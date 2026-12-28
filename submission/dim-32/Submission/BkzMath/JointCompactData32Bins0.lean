import Submission.BkzMath.JointCompactData32Base
import Submission.BkzMath.PackedJointInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointCompactData32
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaJointCert
open HermiteSVP.Bkz.PackedJointInterval
theorem radialBin_ok_0 : checkZubBinI radialCert radialP 0 = true :=
  packedJointBinCheck_sound radialCert radialP 0 (by decide +kernel)
theorem radialBin_ok_1 : checkZubBinI radialCert radialP 1 = true :=
  packedJointBinCheck_sound radialCert radialP 1 (by decide +kernel)
theorem radialBin_ok_2 : checkZubBinI radialCert radialP 2 = true :=
  packedJointBinCheck_sound radialCert radialP 2 (by decide +kernel)
theorem radialBin_ok_3 : checkZubBinI radialCert radialP 3 = true :=
  packedJointBinCheck_sound radialCert radialP 3 (by decide +kernel)
theorem radialBin_ok_4 : checkZubBinI radialCert radialP 4 = true :=
  packedJointBinCheck_sound radialCert radialP 4 (by decide +kernel)

end HermiteSVP.Bkz.JointCompactData32
