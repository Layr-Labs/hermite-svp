import Submission.BkzMath.JointPackedData29Base
import Submission.BkzMath.PackedJointInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointPackedData29
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaJointCert
open HermiteSVP.Bkz.PackedJointInterval
theorem radialBin_ok_25 : checkZubBinI radialCert radialP 25 = true :=
  packedJointBinCheck_sound radialCert radialP 25 (by decide +kernel)
theorem radialBin_ok_26 : checkZubBinI radialCert radialP 26 = true :=
  packedJointBinCheck_sound radialCert radialP 26 (by decide +kernel)
theorem radialBin_ok_27 : checkZubBinI radialCert radialP 27 = true :=
  packedJointBinCheck_sound radialCert radialP 27 (by decide +kernel)
theorem radialBin_ok_28 : checkZubBinI radialCert radialP 28 = true :=
  packedJointBinCheck_sound radialCert radialP 28 (by decide +kernel)
theorem radialBin_ok_29 : checkZubBinI radialCert radialP 29 = true :=
  packedJointBinCheck_sound radialCert radialP 29 (by decide +kernel)

end HermiteSVP.Bkz.JointPackedData29
