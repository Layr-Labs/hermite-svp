import Submission.BkzMath.JointCompactData32Base
import Submission.BkzMath.PackedJointInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointCompactData32
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaJointCert
open HermiteSVP.Bkz.PackedJointInterval
theorem radialBin_ok_15 : checkZubBinI radialCert radialP 15 = true :=
  packedJointBinCheck_sound radialCert radialP 15 (by decide +kernel)
theorem radialBin_ok_16 : checkZubBinI radialCert radialP 16 = true :=
  packedJointBinCheck_sound radialCert radialP 16 (by decide +kernel)
theorem radialBin_ok_17 : checkZubBinI radialCert radialP 17 = true :=
  packedJointBinCheck_sound radialCert radialP 17 (by decide +kernel)
theorem radialBin_ok_18 : checkZubBinI radialCert radialP 18 = true :=
  packedJointBinCheck_sound radialCert radialP 18 (by decide +kernel)
theorem radialBin_ok_19 : checkZubBinI radialCert radialP 19 = true :=
  packedJointBinCheck_sound radialCert radialP 19 (by decide +kernel)

end HermiteSVP.Bkz.JointCompactData32
